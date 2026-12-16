/-
**The record of net/http's sealed predicates under their shared interpretations** (etcd-grove#94 pinH H1v,
2026-12-16): `httpPredsInterp`, `httpPredsLit` (`Preds.lean`) with each interpreted opaque `c` replaced by `c.interp`
(`Interp.lean`, `InterpErr.lean`, `InterpURL.lean`) and `httpCliP`/`httpSrvP` kept. A notation, so that a witness
stated with it names each `c.interp` constant itself, as the pin gate's G-6 matching needs. Consistency-only
(`Interp.lean`).
-/
module

public import Proof.net.http.Interp
public import Proof.net.http.InterpErr
public import Proof.net.http.InterpURL

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace http

/-- **The interpreted record** (a notation, as `httpPredsLit`). -/
scoped notation "httpPredsInterp" => HttpPreds.mk respWriterOpq.interp respHdrsOpq.interp bodyReaderOpq.interp
  bodyFailedOpq.interp bodyStreamOpq.interp respReaderOpq.interp respCloserRaw.interp netErrRaw.interp
  readErrOfRaw.interp respReadAnyRaw.interp reqRestRaw.interp reqCtxRaw.interp reqStreamRaw.interp srvHandedRaw.interp
  srvReqCtxRaw.interp muxOwn.interp transportErrRaw.interp httpCliP httpSrvP urlOf.interp transportOkRaw.interp

end http
end EtcdGrove
end Perennial
