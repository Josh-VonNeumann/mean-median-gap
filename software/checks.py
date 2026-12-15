"""Run the numerical supplement on the current Python interpreter."""
from pathlib import Path
import difflib
import os
import subprocess
import sys

NUM = Path(__file__).resolve().parent / 'numerics'
CASES = ('identities', 'singular', 'ceiling', 'extensions', 'grid',
         'budget', 'spikes', 'power', 'loading', 'window', 'joint', 'layers', 'small', 'tailcap')


def lf(raw):
    """Ignore the CRLF/LF distinction, preserving all other bytes."""
    return raw.replace(b'\r\n', b'\n')


def main():
    names = sys.argv[1:] or CASES
    if not set(names) <= set(CASES):
        raise SystemExit('Available checks are ' + ', '.join(CASES))
    env = dict(os.environ, PYTHONUTF8='1')
    env.pop('PYTHONOPTIMIZE', None)
    for name in names:
        result = 'results' if name == 'singular' else name
        target = NUM / (result + '.txt')
        expected = lf(target.read_bytes())
        output = subprocess.check_output(
            [sys.executable, 'check_' + name + '.py'], cwd=NUM, env=env)
        actual = lf(output)
        if expected != actual:
            diff = difflib.unified_diff(expected.decode().splitlines(True),
                                        actual.decode().splitlines(True),
                                        target.name, 'current run')
            sys.stderr.writelines(diff)
            raise SystemExit('Mismatch in ' + result)
        print('Matched ' + target.name, flush=True)


if __name__ == '__main__':
    main()
