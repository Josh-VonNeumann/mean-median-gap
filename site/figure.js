// The rate formula of Theorem 3.1 for slopes between 1 and 2, m = 1/2 and exact variance (e = 0).
// Plots L^(3/2) / delta^(3/4) against v - v*. The variance formulas are in Section 3.4 of the paper.
(() => {
  const NS = "http://www.w3.org/2000/svg";
  const W = 620, H = 340, M = { l: 44, r: 14, t: 34, b: 52 };
  const X = 0.01, Y = 20, QMAX = 0.14;
  const plot = document.getElementById("plot");
  const slider = document.getElementById("tol");

  const shift = { below: q => -q * q * (7 / 8 - q + q * q / 4), above: q => q * q * (5 / 8 - q * q / 4) };
  const height = (q, d) => {
    const L = Math.min(q > 0 ? Math.sqrt(d / q) : Infinity, q + Math.sqrt(d), Math.sqrt(0.5 - q));
    return Math.pow(L / Math.sqrt(d), 1.5);
  };
  const limit = q => Math.pow(q, -0.75);
  const bisect = (f, lo, hi) => {
    for (let i = 0; i < 80; i++) { const mid = (lo + hi) / 2; f(mid) < 0 ? lo = mid : hi = mid; }
    return (lo + hi) / 2;
  };
  const worst = d => bisect(q => q + Math.sqrt(d) - Math.sqrt(d / q), 1e-9, 0.5);
  const qAt = dv => dv === 0 ? 0 : bisect(q => Math.abs(shift[dv < 0 ? "below" : "above"](q)) - Math.abs(dv), 0, 0.5);

  const sx = v => M.l + (v + X) / (2 * X) * (W - M.l - M.r);
  const sy = y => H - M.b - y / Y * (H - M.t - M.b);
  const sci = d => {
    let e = Math.floor(Math.log10(d) + 1e-9), m = (d / 10 ** e).toFixed(1);
    if (m === "10.0") { m = "1.0"; e += 1; }
    return m + " × 10" + String(e).replace("-", "⁻").replace(/\d/g, c => "⁰¹²³⁴⁵⁶⁷⁸⁹"[c]);
  };
  const el = (tag, attrs, parent, text) => {
    const n = document.createElementNS(NS, tag);
    for (const k in attrs) n.setAttribute(k, attrs[k]);
    if (text) n.textContent = text;
    parent.append(n);
    return n;
  };

  const svg = el("svg", { viewBox: `0 0 ${W} ${H}`, role: "img", "aria-labelledby": "fig-title readout" }, plot);
  for (const y of [0, 5, 10, 15, 20]) {
    el("line", { class: y ? "grid" : "axis", x1: M.l, x2: W - M.r, y1: sy(y), y2: sy(y) }, svg);
    el("text", { x: M.l - 8, y: sy(y) + 5, "text-anchor": "end" }, svg, String(y));
  }
  for (const v of [-0.01, -0.005, 0, 0.005, 0.01]) {
    el("line", { class: "axis", x1: sx(v), x2: sx(v), y1: sy(0), y2: sy(0) + 5 }, svg);
    const anchor = v === 0.01 ? "end" : v === -0.01 ? "start" : "middle";
    el("text", { x: sx(v), y: sy(0) + 23, "text-anchor": anchor }, svg,
      v === 0 ? "v⋆" : (v < 0 ? "−" : "+") + Math.abs(v));
  }
  el("text", { x: (M.l + W - M.r) / 2, y: H - 5, "text-anchor": "middle" }, svg, "Variance, relative to the peak variance v⋆ = 37/192");
  const yName = el("text", { x: 4, y: 18, class: "name" }, svg, "Largest distance ÷ δ");
  el("tspan", { dy: "-0.35em", "font-size": "0.72em" }, yName, "3/4");

  const path = f => {
    const pts = [];
    for (const side of ["below", "above"]) {
      const part = [];
      for (let i = 0; i <= 700; i++) {
        const q = QMAX * (i / 700) ** 2;
        const v = shift[side](q);
        if (Math.abs(v) > X) break;
        const y = f(q);
        if (y <= Y) part.push([sx(v), sy(y)]);
      }
      pts.push(part);
    }
    return pts;
  };
  const d = pts => pts.length ? "M" + pts.map(p => p[0].toFixed(2) + " " + p[1].toFixed(2)).join("L") : "";
  const lim = path(q => q > 0 ? limit(q) : Infinity);
  el("path", { class: "limit", d: d(lim[0]) + d(lim[1]) }, svg);
  const curve = el("path", { class: "curve" }, svg);
  const dots = [0, 1].map(() => el("circle", { class: "worst", r: 6 }, svg));
  el("text", { x: sx(0.0017), y: sy(18.2), class: "name" }, svg, "Limit as δ → 0");

  const hair = el("line", { class: "hair", y1: sy(Y), y2: sy(0), visibility: "hidden" }, svg);
  const tip = document.createElement("div");
  tip.className = "tip"; tip.hidden = true;
  const tipValue = document.createElement("b"), tipLabel = document.createElement("div");
  tip.append(tipValue, tipLabel);
  plot.append(tip);

  let delta, hover = null;
  const showTip = () => {
    const on = hover !== null;
    tip.hidden = !on;
    hair.setAttribute("visibility", on ? "visible" : "hidden");
    if (!on) return;
    const q = qAt(hover);
    hair.setAttribute("x1", sx(hover)); hair.setAttribute("x2", sx(hover));
    tipValue.textContent = height(q, delta).toFixed(1);
    tipLabel.textContent = hover === 0 ? "at v⋆" : (hover < 0 ? "at v⋆ − " : "at v⋆ + ") + Math.abs(hover).toFixed(4);
    const box = plot.getBoundingClientRect(), px = sx(hover) / W * box.width;
    tip.style.left = (px > box.width / 2 ? px - tip.offsetWidth - 10 : px + 10) + "px";
    tip.style.top = (M.t / W * box.width + 4) + "px";
  };
  svg.addEventListener("pointermove", ev => {
    const box = svg.getBoundingClientRect();
    const v = ((ev.clientX - box.left) / box.width * W - M.l) / (W - M.l - M.r) * 2 * X - X;
    hover = Math.abs(v) <= X ? Math.round(v * 1e4) / 1e4 : null;
    showTip();
  });
  svg.addEventListener("pointerleave", () => { hover = null; showTip(); });

  const draw = () => {
    delta = 10 ** -slider.value;
    const q = worst(delta), top = height(q, delta), lo = shift.below(q), hi = shift.above(q);
    const parts = path(x => height(x, delta));
    // Put the corner itself on each branch, so the drawn peak is exact.
    [lo, hi].forEach((v, i) => {
      const x = sx(v), at = parts[i].findIndex(p => i ? p[0] > x : p[0] < x);
      parts[i].splice(at < 0 ? parts[i].length : at, 0, [x, sy(top)]);
      dots[i].setAttribute("cx", x); dots[i].setAttribute("cy", sy(top));
    });
    curve.setAttribute("d", d(parts[0]) + d(parts[1]));
    document.getElementById("tol-value").textContent = sci(delta);
    slider.setAttribute("aria-valuetext", "delta " + delta.toExponential(1));
    document.getElementById("readout").textContent =
      `The worst variances (red) sit ${(-lo).toFixed(4)} below and ${hi.toFixed(4)} above v⋆. There the value is ${top.toFixed(1)}. At v⋆ itself it is always 1.`;
    showTip();
  };
  slider.addEventListener("input", draw);
  draw();

  const body = document.querySelector("#peak-table tbody");
  for (const k of [3, 3.5, 4, 4.5, 5]) {
    const t = 10 ** -k, q = worst(t), tr = document.createElement("tr");
    for (const s of [sci(t), height(q, t).toFixed(1), (-shift.below(q)).toFixed(4), shift.above(q).toFixed(4)]) {
      const td = document.createElement("td"); td.textContent = s; tr.append(td);
    }
    body.append(tr);
  }

  const copy = document.getElementById("copy");
  copy.addEventListener("click", async () => {
    const pre = document.getElementById("bibtex");
    try {
      await navigator.clipboard.writeText(pre.textContent);
      copy.textContent = "Copied BibTeX";
    } catch {
      getSelection().selectAllChildren(pre);
      copy.textContent = "Press Ctrl+C to copy";
    }
    setTimeout(() => { copy.textContent = "Copy BibTeX"; }, 2500);
  });
})();
