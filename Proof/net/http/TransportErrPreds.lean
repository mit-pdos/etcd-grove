/-
HTTP error laws only project transportErrRaw. Keep their literal predicate
record independent of the response reader's dispatch and io package state.
-/
module

public import Proof.net.http.Preds

@[expose] public section

namespace Perennial.EtcdGrove.http

/-- The original sealed predicates for the two transport error laws (#94).
No reader capability is produced or consumed by either law. -/
scoped notation "httpTransportErrLit" => HttpPreds.mk respWriterOpq respHdrsOpq bodyReaderOpq bodyFailedOpq bodyStreamOpq
  respReaderOpq respCloserRaw netErrRaw readErrOfRaw respReadAnyRaw reqRestRaw reqCtxRaw reqStreamRaw srvHandedRaw
  srvReqCtxRaw muxOwn transportErrRaw httpCliP httpSrvP urlOf transportOkRaw

end Perennial.EtcdGrove.http
