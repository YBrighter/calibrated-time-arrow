#!/usr/bin/env python3
"""Verify the public selection only; historical records may have restricted dependencies."""
import base64, hashlib, json, sys
from pathlib import Path
root=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent.parent
def load(p): return json.loads(p.read_text())
def ni(b): return "ni:///sha-256;"+base64.urlsafe_b64encode(hashlib.sha256(b).digest()).decode().rstrip("=")
c=load(root/"catalog.json"); loc=c["locators"]
assert hashlib.sha256((root/"catalog.json").read_bytes()).hexdigest()==load(root/"discovery.json")["catalogs"][0]["sha256"]
for n,l in loc.items():
 p=(root/l["path"]).resolve(); assert p.is_relative_to(root) and p.is_file() and ni(p.read_bytes())==n
 if l["kind"]=="record":
  r=load(p); assert all(loc[d["id"]]["kind"]==d["kind"] for d in r.get("requires",[]))
for e in c["entry"]: assert loc[e["id"]]["kind"]=="record" and load(root/loc[e["id"]]["path"])["kind"]==e["kind"]
a=load(root/"provenance/public-availability.json")
for n,l in a["historical_objects"].items():
 if l.get("path"):
  p=(root/l["path"]).resolve(); assert p.is_relative_to(root) and ni(p.read_bytes())==n
print("PASS: public catalog and retained historical byte identities. Not a scientific review.")
