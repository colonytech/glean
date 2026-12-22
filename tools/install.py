"""Install an opt-in elan toolchain, without changing the user's default."""
import os
import shutil
import subprocess as sp
from pathlib import Path

root = Path(__file__).resolve().parents[1]
src = root / '.build/toolchain'
version = sp.check_output([src/'bin/glean', '--glean-version'], text=True).split()[1]
base = Path(os.environ.get('XDG_DATA_HOME', Path.home()/'.local/share')) / 'glean'
dest = base / version
if dest.exists():
    raise SystemExit(f'{dest} already exists. Choose a fresh XDG_DATA_HOME or use the checkout directly.')
if any(row.split()[0] == 'glean' for row in sp.check_output(['elan','toolchain','list'],
        text=True).splitlines() if row.strip()):
    raise SystemExit('elan already has a toolchain named glean')
base.mkdir(parents=True, exist_ok=True)
shutil.copytree(src, dest, symlinks=True)
sp.run(['elan','toolchain','link','glean',dest],check=True)
sp.run(['lean','+glean','--glean-version'],check=True)
sp.run(['lake','+glean','env','lean','--glean-version'],check=True,cwd=root)
