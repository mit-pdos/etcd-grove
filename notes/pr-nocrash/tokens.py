import json,sys,glob,os,re
# per agent transcript: sum usage over assistant messages (dedupe by message id); find PR number from first user prompt
for d in sys.argv[1:]:
  for f in sorted(glob.glob(os.path.join(d,'agent-*.jsonl'))):
    seen={}; pr=None; first=None; last=None
    for line in open(f):
      try: e=json.loads(line)
      except: continue
      ts=e.get('timestamp'); first=first or ts; last=ts or last
      m=e.get('message') or {}
      if pr is None and e.get('type')=='user':
        c=m.get('content'); s=c if isinstance(c,str) else json.dumps(c)
        mm=re.search(r'etcd-io/etcd#(\d+)',s); pr=mm and int(mm.group(1))
      if e.get('type')=='assistant' and m.get('usage'):
        seen[m.get('id')]=m['usage']
    u={k:sum(x.get(k,0) or 0 for x in seen.values()) for k in ('input_tokens','output_tokens','cache_read_input_tokens','cache_creation_input_tokens')}
    print(json.dumps(dict(pr=pr,file=os.path.basename(f),turns=len(seen),first=first,last=last,**u)))
