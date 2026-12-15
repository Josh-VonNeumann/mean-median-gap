# Literature and priority check

**Search of 15 December 2026, edited for publication on 16 December 2026**

A large language model carried out this search and wrote this note, so "I" below means the model. No expert has reviewed it. A second model, Claude Opus 5.5, compared a main cited passage from eight of the sources with author copies: Alfonsi and Jourdain, Bernard et al., Burchard et al., Domínguez Corella and Wachsmuth, Gerhold and Gülüm, Mazari, Wachsmuth, and Wang et al. They matched. It did not compare the rest.

The comparison uses author versions where indicated. External theorem numbers refer to the linked copies. Numbers without a source refer to [the paper](manuscript.pdf).

## What the search supports

The strongest claim concerns how the distance to the optimizer depends jointly on the rank of a moving switch and two error tolerances. The main competitor must obey the same slope band. At exact variance the competitor and reference must have exactly the same variance at every value of the tolerance. I found no theorem in the sources checked that supplied the two-sided estimate (3.2) with this quantification and the resulting necessary and sufficient localization. This is a search result with limits. It neither establishes priority nor excludes a result hidden under other terminology.

For fixed rank and a fixed nondegenerate band, the statement worth emphasizing is that the uniform square-root order occurs at levels whose distance from the peak is comparable to the two-thirds power of the gap tolerance, while the peak itself retains the faster three-quarter power. A generic square-root upper bound, the three-quarter exponent in isolation, a switching optimizer, an indemnity layer, and the existence of a positive growth modulus each have relevant precedents. Distinguish the claims at exact variance from the one-sided approach to the peak for a variance ceiling.

## Four comparisons used in the paper

1. **A uniform bathtub estimate already exists.** In [Mazari, Proposition 14, (4.14)–(4.17), author's PDF p. 18](https://cvgmt.sns.it/media/doc/paper/5029/M2020-QuantControl.pdf#page=18), the family of radial weights has a common positive lower bound on the magnitude of the derivative at the prescribed threshold. The estimate concerns the square of an ordinary $L^1$ control error. The slope magnitude of the signed factor $(1-t)(t-\tau)$ at $t=\tau$ is $1-\tau$, which goes to zero. The corresponding absolute product has the same one-sided slope magnitudes. This explains why the quoted hypothesis on a family cannot simply be invoked here. It does not exclude variants of the principle. [Journal entry](https://doi.org/10.1016/j.na.2021.112649).
2. **Loss-dependent bounds on marginal payments have an explicit precedent.** [Zhuang et al., Theorem 3.1, (18), pp. 11–12 in the author version](https://livrepository.liverpool.ac.uk/3002477/1/Waterloo.pdf#page=11) give a rule using the lower and upper marginal bounds off a zero set, with freedom on that set. [Weng, p. 18, point (3)](https://xblk.ecnu.edu.cn/starf/Assets/userfiles/files/2020-1-3-Discussion%20on%20the%20paper%20Optimal%20reinsurance%20design%20based%20on%20risk%20measures%20a%20review%20by%20Yichun%20Chi%20and%20Jun%20Cai.pdf#page=4) explicitly discusses varying the two ordered bounds. The incentive argument there for strictly increasing retention concerns an **upper** bound below one on the payment derivative. A positive payment floor in the present paper guarantees a minimum share of additional losses. It needs its own interpretation. The new question is how changing this constraint affects the order of the error for nearly optimal payments. [Weng, journal entry](https://doi.org/10.1080/24754269.2020.1765129).
3. **Stability has a different established meaning in reinsurance.** [Balbás, Balbás and Heras, abstract and Section 1](https://e-archivo.uc3m.es/bitstreams/f89e572a-17cd-40c4-8fcc-8b561507d530/download#page=1) seek an optimal retention that remains optimal across risk measures in a discrete model. In each comparison in Section 6 the contract varies under a common criterion and loss law. Uniformity over loadings and ceilings is a second quantifier. [Journal entry](https://doi.org/10.1016/j.ejor.2011.05.035).
4. **Recent layer results overlap in shape.** [Zhang and Jiang (2026), equation (4), Theorem 3.2 and Corollary 3.1](https://www.sciencedirect.com/science/article/pii/S0167668725001489) treat a premium of the form $\mathbb E[h(I(X))]$ for an increasing strictly convex function. Their VaR cases include zero, capped and layered payments. A quadratic $h$ gives a second moment, whereas the present variance charge also subtracts the squared payment mean. The structural outcome alone cannot carry the contribution. [Journal entry](https://doi.org/10.1016/j.insmatheco.2025.103202).

## Testing the main distinction

Let $f$ denote the normalized slope error in oriented coordinates and let $Z$ be its centered primitive. Integration by parts gives the exact identity

$$
 \Vert Z\Vert _2
 =\sup\left\lbrace \left|\int_0^1 f(t)u(t)\,dt\right|
      :u\in H^1_0(0,1),\ \Vert u'\Vert _2\le 1\right\rbrace .
$$

Indeed $Z'=f$ and both boundary terms vanish. If $Z$ is nonzero, take $u(x)=\int_0^x Z(t)\,dt/\Vert Z\Vert _2$. Centering gives $u(1)=0$. Thus a search for prior results must include weak norms on controls. The identity is elementary. A quadratic lower bound on the objective error in this dual norm gives a square-root bound on the centered distance. The fixed-level result would require a stronger power in that relation. In particular, the exact-variance three-quarter upper rate implies a local lower bound of order $\Vert Z\Vert _2^{4/3}$ on the deficit, with level-dependent constants.

| Candidate | Scope checked | Remaining distinction |
|---|---|---|
| [Aronna et al. (2012), Definitions 5.1–5.3 and Theorem 5.5](https://www.aimsciences.org/article/exportPdf?id=bcb2513d-1f6b-423c-b02a-0da485b80801) | Quadratic growth in the integrated control and its terminal value under second-order hypotheses, for scalar control. | Integrated control is an established device. The present rate uses an exact variance identity for a centered primitive and matching feasible competitors. |
| [Domínguez Corella, Jork and Veliov (2022), Proposition 6.4, pp. 27–28](https://www.esaim-cocv.org/articles/cocv/pdf/2022/01/cocv220081.pdf#page=27) | Sublevel measure implies first-order growth. The converse there uses a positive box width. | A claim that all prior arguments need isolated simple zeros would be inaccurate. The product weight yields useful slope estimates by sublevels alone. The additional task is to quantify the primitive. |
| [Domínguez Corella and Wachsmuth (2024), Proposition 2.12 in the preprint](https://arxiv.org/pdf/2307.05418#page=5) | Positive nondecreasing modulus of local objective growth at a strict bang-bang minimizer, as a function of the $L^1$ control error. [Published article](https://doi.org/10.1137/23M1586446). | The modulus is defined by an infimum. This proposition does not identify the two-sided powers or a moving worst level. |
| [Wachsmuth (2026), Assumption 3.1, Theorems 3.3 and 4.11 in the preprint](https://arxiv.org/pdf/2602.14632) | Weak norms in dual Bessel potential spaces and second-order growth for an elliptic problem. The structural condition in Section 3 requires a nonzero gradient on the zero set. [Journal entry](https://doi.org/10.1137/26M1853623). | This is a reason to avoid claiming novelty for the use of a weak norm. The derivative at the moving switch in the present problem loses its uniform lower bound. The limiting product has a double zero. |
| [Burchard, Carazzato and Topaloglu (2024), Remark 4.3 in the author copy](https://ihsantopaloglu.github.io/papers/BuCaTo23.pdf#page=22) | Their exterior transport example shifts the two end blocks. For squared cost the exterior deficit is $4\varepsilon^2(1-\varepsilon)$. | Direct comparison to the uniform law gives ordinary $W_2^2=2\varepsilon^3$ and a variance increase of $2\varepsilon^2$. The ordinary-distance calculation is our inference. The support has gaps. No priority claim should rest on the three-quarter power alone. |

The elementary cancellation also needs careful wording. For $0<\tau<1$, $H_\varphi(\tau)$ and the lower estimate for $\Phi(\tau)$ share a factor $\tau(1-\tau)$. This bounds the coefficient of the correction uniformly. At the endpoint set the coefficient to zero. The proof requires boundedness of that coefficient and separate treatment of the endpoint. It makes no claim that the chosen coefficient extends continuously.

## Probability and insurance checks

- [O'Cinneide (1990), pp. 292–293](https://gwern.net/doc/statistics/probability/1990-ocinneide.pdf#page=2) discusses equality for any median. [Gushchin and Borzykh (2017), Theorem 5(i) and Example 1](https://www.vmsta.org/journal/VMSTA/article/99/file/pdf#page=10) connect integrated quantile order to convex order and use a two-point least law at fixed tail probability to recover Cantelli's bound. The elementary comparison in Section 1.2 should remain background.
- [Kupper and Zapata (2025), Proposition 5.10](https://d-nb.info/1369387342/34#page=14) assume bounded variation for the family of quantiles. The binary join and the ordering of residual increments require separate attention when the reference has unbounded support.
- [Bernard, Pesenti and Vanduffel (2024), Proposition 4.6](https://cris.vub.be/ws/portalfiles/portal/120946259/98239382.pdf#page=19) take a radius about a reference law as a constraint when extremizing VaR. The radius about the optimizing law is an output here. The same direction of optimization appears in recent work on [unimodality and a Wasserstein ball](https://arxiv.org/abs/2511.08662) and [symmetry and a Wasserstein ball](https://arxiv.org/abs/2611.01003). These two recent records were screened at abstract level.
- [Ma and Li, publisher abstract](https://www.sciencedirect.com/science/article/pii/S0167715226003792) imposes a density ceiling at given moments. A ceiling permits separated support. The statement in the introduction should stay within the abstract. [Khribch and Chérief-Abdellatif, December 2026, abstract](https://arxiv.org/abs/2612.04017) constrain the two-sided tail probability and seek an upper bound in convex order. Their envelope bounds a different object from the increments of the quantile.
- [Wang et al. (2026), Problem 1 and Remark 2.1, author copy pp. 8–9](https://saasresearch.hku.hk/~tjboonen/files/WBJZ-2026-EJOR.pdf#page=8) use a strictly positive variance ceiling. The coefficient of the variance in their equation (2.7) is half their parameter. [Theorems 5.1–5.2, pp. 22–24](https://saasresearch.hku.hk/~tjboonen/files/WBJZ-2026-EJOR.pdf#page=22) address inner and outer sample approximations, including convergence of solution sets. Theorem 5.1 states its pointwise result for a positive multiplier. The present comparison applies to every admissible contract meeting the excess-cost budget under a specified loss law. A sampling guarantee would require additional analysis.
- [Gerhold and Gülüm (2019), Proposition 6.1, author copy p. 21](https://fam.tuwien.ac.at/~sgerhold/pub_files/papers/peacocks_nearby.pdf#page=21) supplies the least-law precedent in a stop-loss ball with a prescribed mean. [Alfonsi and Jourdain (2020), Propositions 2.7–2.9](https://www.numdam.org/item/10.1051/ps/2020013.pdf#page=5) treat the coupling comparison and scalar equality structure. The distinction in Appendix A concerns restoration of a prescribed second moment along a sequence.
- [Bołbotowski and Bouchitté, Theorem 3.1](https://arxiv.org/abs/2511.00232) give the optimal universal factor in $W_2^2\le4Z_2$. Section 8 uses a one-sided deficit, a common increment envelope and comparison-class sharpness. The interpolation power by itself has earlier precedents.

## How the search was conducted

The web and full-text arXiv searches used clusters of terms including the following. Titles and abstracts were screened for the direction of the optimization, the norm, what is held fixed, and whether the constants depend on the switch. Promising cases were checked at the cited statements. Preprints and papers from 2025–2026 were targeted alongside earlier references.

| Area | Representative search terms |
|---|---|
| Extremal probability | mean median gap, sharp quantile bound, Cantelli stability, dispersive order, bounded density, Lipschitz quantile, prescribed variance, worst-case VaR |
| Alternative formulations | Ostrowski inequality, bounded derivative, fixed second moment, weak norms, negative Sobolev norms, primitive of control, integrated controls, Goh transformation |
| Growth near a switch | quantitative bathtub principle, bang-bang growth, sublevel sets, coalescing switches, switching function, moving boundary, strong metric subregularity |
| Insurance | near-optimal indemnity, optimal reinsurance stability, marginal indemnification, varying bounds, variance premium, convergence of sample approximation, distortion risk measures |
| Moment bounds | convex order, stop-loss distance, prescribed covariance, maximal Wasserstein distance, Zolotarev, sharp interpolation |

This search did not exhaust subscription indexes, citation networks, theses or unpublished work. It checked the particular propositions identified above. No assertion is made about every other theorem in the cited papers. A useful adverse test is to derive the complete scale at fixed band from a pre-existing weak-norm growth theorem with constants independent of the switch, then check whether its admissible class also gives lower constructions at equal variance.

## Bibliographic ledger

The paper has 50 entries. Its supplement has 3, of which Alfonsi and Jourdain is shared. The 52 distinct works include 50 with article or chapter DOIs. For each of these the [Crossref works API](https://api.crossref.org/works) returned an identifiable record. The comparison considered names, titles, volume and pagination or article numbers, allowing initials, typography and issue dates. Metadata establish a bibliographic match only. The two remaining entries use repository records.

- [Domínguez Corella, Quincampoix and Veliov](https://arxiv.org/abs/2511.14475) is listed in volume 6 (2021), 1119–1137. [Domínguez Corella and Veliov](https://arxiv.org/abs/2511.14459) is a 2022 chapter. Both arXiv records show 18 November 2025 as the deposit date.
- [Felgenhauer, Poggiolini and Stefani](https://flore.unifi.it/handle/2158/372463) is confirmed by the University of Florence record, volume 38, issue 4B (2009), 1305–1325. The EuDML endpoint returned an access error during this pass. The Florence link is an alternative.
- [Naldi and Savaré](https://ems.press/journals/rlm/articles/4719684) is cited by the publisher as volume 32 (2021), issue 4, pp. 725–750, with actual publication in 2022. Retain the publisher's recommended citation year.
- [Mallows](https://gwern.net/doc/statistics/probability/1990-mallows.pdf#page=1) appears on p. 257 of the 1991 letters collection. Its DOI resolves at the level of the collection, pp. 256–262.
- [Ma and Li, registered issue](https://api.crossref.org/works/10.1016/j.spl.2026.111015) is volume 242, March 2027, article 111015. The issue is forthcoming at the date of this check.

The ledger uses the original TeX keys. The printed volume year takes precedence over the early online date. The Naldi and Savaré row follows the publisher citation.

| Key | First author | Year | Volume | Pages or article | DOI |
|---|---|---|---|---|---|
| AJ | Alfonsi | 2020 | 24 | 703–717 | [10.1051/ps/2020013](https://doi.org/10.1051/ps/2020013) |
| ABDL | Aronna | 2012 | 2 | 511–546 | [10.3934/naco.2012.2.511](https://doi.org/10.3934/naco.2012.2.511) |
| Assa | Assa | 2015 | 61 | 70–75 | [10.1016/j.insmatheco.2014.11.007](https://doi.org/10.1016/j.insmatheco.2014.11.007) |
| BBH | Balbás | 2011 | 214 | 796–804 | [10.1016/j.ejor.2011.05.035](https://doi.org/10.1016/j.ejor.2011.05.035) |
| BD | Basu | 1997 | 41 | 210–223 | [10.1137/s0040585x97975447](https://doi.org/10.1137/s0040585x97975447) |
| BPV | Bernard | 2024 | 34 | 774–818 | [10.1111/mafi.12414](https://doi.org/10.1111/mafi.12414) |
| BirP | Birghila | 2019 | 88 | 30–43 | [10.1016/j.insmatheco.2019.05.005](https://doi.org/10.1016/j.insmatheco.2019.05.005) |
| BB | Bołbotowski | 2026 | 196 | 3139–3155 | [10.1007/s00440-026-01527-4](https://doi.org/10.1007/s00440-026-01527-4) |
| BJ | Boonen | 2025 | 120 | 61–78 | [10.1016/j.insmatheco.2024.11.003](https://doi.org/10.1016/j.insmatheco.2024.11.003) |
| BCT | Burchard | 2024 | 30 | 80 | [10.1051/cocv/2024068](https://doi.org/10.1051/cocv/2024068) |
| BMW | Burzoni | 2022 | 134 | 106297 | [10.1016/j.jbankfin.2021.106297](https://doi.org/10.1016/j.jbankfin.2021.106297) |
| CCY | Cheung | 2015 | 64 | 409–416 | [10.1016/j.insmatheco.2015.06.005](https://doi.org/10.1016/j.insmatheco.2015.06.005) |
| Chi | Chi | 2012 | 51 | 310–321 | [10.1016/j.insmatheco.2012.05.005](https://doi.org/10.1016/j.insmatheco.2012.05.005) |
| CZZ | Chi | 2024 | 115 | 62–82 | [10.1016/j.insmatheco.2023.12.005](https://doi.org/10.1016/j.insmatheco.2023.12.005) |
| DJV | Domínguez Corella | 2022 | 28 | 79 | [10.1051/cocv/2022075](https://doi.org/10.1051/cocv/2022075) |
| DCQV | Domínguez Corella | 2021 | 6 | 1119–1137 | [arXiv record](https://arxiv.org/abs/2511.14475) |
| DCV | Domínguez Corella | 2022 | LNCS 13127 | 306–313 | [10.1007/978-3-030-97549-4_35](https://doi.org/10.1007/978-3-030-97549-4_35) |
| DCW | Domínguez Corella | 2024 | 62 | 1669–1689 | [10.1137/23M1586446](https://doi.org/10.1137/23M1586446) |
| Fel | Felgenhauer | 2003 | 41 | 1843–1867 | [10.1137/s0363012901399271](https://doi.org/10.1137/s0363012901399271) |
| FPS | Felgenhauer | 2009 | 38 | 1305–1325 | [Florence record](https://flore.unifi.it/handle/2158/372463) |
| GG | Gerhold | 2019 | 129 | 2406–2436 | [10.1016/j.spa.2018.07.007](https://doi.org/10.1016/j.spa.2018.07.007) |
| GH | Gilat | 1993 | 47 | 279–283 | [10.1111/j.1467-9574.1993.tb01424.x](https://doi.org/10.1111/j.1467-9574.1993.tb01424.x) |
| GB | Gushchin | 2017 | 4 | 285–314 | [10.15559/17-vmsta88](https://doi.org/10.15559/17-vmsta88) |
| HS | Hotelling | 1932 | 3 | 141–142 | [10.1214/aoms/1177732911](https://doi.org/10.1214/aoms/1177732911) |
| KZ | Kupper | 2025 | 516 | 109430 | [10.1016/j.fss.2025.109430](https://doi.org/10.1016/j.fss.2025.109430) |
| LSWY | Li | 2018 | 9 | 190–218 | [10.1137/17m1126138](https://doi.org/10.1137/17m1126138) |
| ML | Ma | 2027 | 242 | 111015 | [10.1016/j.spl.2026.111015](https://doi.org/10.1016/j.spl.2026.111015) |
| Maj | Majindar | 1962 | 33 | 1192–1194 | [10.1214/aoms/1177704482](https://doi.org/10.1214/aoms/1177704482) |
| Mall | Mallows (letters) | 1991 | 45 | 256–262 | [10.1080/00031305.1991.10475815](https://doi.org/10.1080/00031305.1991.10475815) |
| Mar | Maruyama | 2024 | 13 | e710 | [10.1002/sta4.710](https://doi.org/10.1002/sta4.710) |
| Maz | Mazari | 2022 | 215 | 112649 | [10.1016/j.na.2021.112649](https://doi.org/10.1016/j.na.2021.112649) |
| MS | Müller | 2006 | 16 | 1024–1043 | [10.1137/040611021](https://doi.org/10.1137/040611021) |
| OC | O’Cinneide | 1990 | 44 | 292–293 | [10.1080/00031305.1990.10475743](https://doi.org/10.1080/00031305.1990.10475743) |
| OV | Osmolovskii | 2020 | 26 | 47 | [10.1051/cocv/2019046](https://doi.org/10.1051/cocv/2019046) |
| PZ | Panaretos | 2019 | 6 | 405–431 | [10.1146/annurev-statistics-030718-104938](https://doi.org/10.1146/annurev-statistics-030718-104938) |
| Pin | Pinelis | 2009 | 14 | 663–727 | [10.1214/ejp.v14-633](https://doi.org/10.1214/ejp.v14-633) |
| Pog | Poggiolini | 2017 | 55 | 3779–3798 | [10.1137/16m1083761](https://doi.org/10.1137/16m1083761) |
| PS | Poggiolini | 2016 | 22 | 688–709 | [10.1051/cocv/2015021](https://doi.org/10.1051/cocv/2015021) |
| PSV | Preininger | 2019 | 27 | 381–404 | [10.1007/s11228-018-0488-1](https://doi.org/10.1007/s11228-018-0488-1) |
| PV | Preininger | 2018 | 70 | 221–238 | [10.1007/s10589-018-9981-6](https://doi.org/10.1007/s10589-018-9981-6) |
| QV | Quincampoix | 2013 | 51 | 4118–4137 | [10.1137/130914383](https://doi.org/10.1137/130914383) |
| RR | Rachev | 1990 | 22 | 350–374 | [10.2307/1427540](https://doi.org/10.2307/1427540) |
| Rio | Rio | 2009 | 45 | 802–817 | [10.1214/08-aihp187](https://doi.org/10.1214/08-aihp187) |
| vD | von Daniels | 2018 | 70 | 295–320 | [10.1007/s10589-017-9976-8](https://doi.org/10.1007/s10589-017-9976-8) |
| Wac | Wachsmuth | 2026 | 64 | 4448–4470 | [10.1137/26M1853623](https://doi.org/10.1137/26M1853623) |
| Wang | Wang | 2026 | 333 | 261–278 | [10.1016/j.ejor.2026.01.002](https://doi.org/10.1016/j.ejor.2026.01.002) |
| Weng | Weng | 2020 | 4 | 16–19 | [10.1080/24754269.2020.1765129](https://doi.org/10.1080/24754269.2020.1765129) |
| XZZ | Xu | 2019 | 29 | 659–692 | [10.1111/mafi.12185](https://doi.org/10.1111/mafi.12185) |
| ZJ | Zhang | 2026 | 126 | 103202 | [10.1016/j.insmatheco.2025.103202](https://doi.org/10.1016/j.insmatheco.2025.103202) |
| Zhuang | Zhuang | 2016 | 67 | 65–76 | [10.1016/j.insmatheco.2015.12.003](https://doi.org/10.1016/j.insmatheco.2015.12.003) |
| GJ | Gozlan | 2020 | 120 | 434–463 | [10.1112/plms.12302](https://doi.org/10.1112/plms.12302) |
| NS | Naldi | 2021 | 32 | 725–750 | [10.4171/rlm/955](https://doi.org/10.4171/rlm/955) |
