"""Replay unchanged exact certificates; compare historical stdout byte-for-byte."""
import subprocess, sys
from pathlib import Path
root=Path(__file__).resolve().parents[1]
for name,expected in [("check_e01.py","E01-expected.log"),("check_z01.py","Z01-expected.log")]:
    result=subprocess.run([sys.executable,"-B",str(root/"reproduce"/name)],cwd=root,check=True,capture_output=True)
    assert result.stdout==(root/"evidence"/expected).read_bytes(), name+": stdout mismatch"
    assert not result.stderr, result.stderr
    print(name+": exact stdout matches historical log")
