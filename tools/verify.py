"""Check the published files and recorded dependency graphs. Python 3.10+."""
import argparse
from hashlib import sha256
from pathlib import Path
import difflib
import re
import subprocess
import sys

from verify_lean_ledger import verify as ledger

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / 'formal'
RECORDS = FORMAL / 'records'
DATA = ROOT / 'computations'


def require(value, detail):
    if not value:
        raise ValueError(detail)


def manifest():
    target = ROOT / 'SHA256SUMS'
    seen = set()
    for record in target.read_text(encoding='ascii').splitlines():
        expected, name = record.split('  ', 1)
        require(re.fullmatch(r'[a-f0-9]{64}', expected), name)
        actual = (ROOT / name).resolve()
        require(actual.is_relative_to(ROOT) and actual.is_file(), name)
        require(name not in seen, name)
        require(sha256(actual.read_bytes()).hexdigest() == expected,
                'file changed relative to the published edition: ' + name)
        seen.add(name)
    for entry in ['LocalParameters.pdf', 'paper/main.tex', 'README.md',
                  'formal/LocalIndex.lean', 'formal/TwistSeparation.lean']:
        require(entry in seen, entry)
    print('File digests matched for', len(seen), 'listed files')


def inventories():
    index = (FORMAL / 'MODULES.md').read_text(encoding='utf-8')
    sources = sorted(FORMAL.rglob('*.lean'))
    sources = [p for p in sources if '.lake' not in p.parts]
    require(len(sources) == 102, 'unexpected project source count')
    for p in sources:
        ref = p.relative_to(FORMAL).as_posix()
        require('](' + ref + ')' in index, 'unindexed module ' + ref)
        require(len(p.read_text(encoding='utf-8').splitlines()) > 0, ref)
    print('Indexed Lean files', len(sources))
    declared = {'propext', 'Classical.choice', 'Quot.sound'}
    count = 0
    for name, log in [('LocalIndex', 'IndexAx.out'),
                      ('TwistSeparation', 'RotationAx.out')]:
        audit = (FORMAL / (name + 'Audit.lean')).read_text(encoding='utf-8')
        names = re.findall(r'^#print axioms (\S+)$', audit, re.MULTILINE)
        observed = []
        for line in (RECORDS / log).read_text(encoding='utf-8').splitlines():
            part = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
            require(part is not None, line)
            require(set(part[2].split(', ')) <= declared, line)
            observed.append(part[1])
        require(names and names == observed, 'audit names differ in ' + name)
        count += len(names)
    require(count == 12, 'core audit count')
    print('Recorded declaration audits', count)
    phase = (RECORDS / 'phase-point/PhaseAudit1.out').read_text(encoding='utf-8')
    for name, n in [('PhasePoint.Calibration', 72), ('PhasePoint.extract', 78),
                    ('PhasePointAudit.library_application', 83)]:
        require(f'{name}: {n} immediate users of sorryAx' in phase, name)
    print('Known statement-interface dependencies are disclosed in the phase record')


def examples():
    for script, report in [('check_jacobi.py', 'jacobi_run.txt'),
                           ('check_thresholds.py', 'threshold_run.txt')]:
        run = subprocess.run([sys.executable, '-B', '-X', 'utf8', script],
                             cwd=DATA, check=True, stdout=subprocess.PIPE,
                             encoding='utf-8')
        expected = (DATA / report).read_text(encoding='utf-8')
        if expected.splitlines() != run.stdout.splitlines():
            diff = difflib.unified_diff(expected.splitlines(), run.stdout.splitlines(),
                                        fromfile=report, tofile='computed')
            raise ValueError('\n'.join(diff))
        print(script, 'matched', report, '|', run.stdout.splitlines()[-1])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--examples', action='store_true',
                   help='rerun the two finite computations and compare all output rows')
    p.add_argument('--working-copy', action='store_true',
                   help='omit the digest check when working on a modified source tree')
    args = p.parse_args()
    if not args.working_copy:
        manifest()
    inventories()
    ledger(RECORDS / 'erh384')
    ledger(RECORDS / 'sensor382', entry=FORMAL / 'research/FrobeniusInputs.lean')
    if args.examples:
        examples()
    print('These checks do not invoke Lean or verify the full mathematical paper.')


if __name__ == '__main__':
    main()
