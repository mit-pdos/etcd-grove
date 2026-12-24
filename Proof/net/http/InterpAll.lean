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

noncomputable section
variable [GooseExts] [GoGlobalContext]

/-- The model of a client response body's `Read` (each of `noBody`, `*body`, `*bodyEOFSignal`, `*gzipReader`,
`*cancelTimerBody`): `return 0, io.EOF`. A go1.27.3 behaviour of each: `noBody.Read` always (`http.go:194`); `*body`'s
on a nil body (`transfer.go:847-849`) and once its source is at EOF; `*bodyEOFSignal`'s once a read returned `io.EOF`
(its sticky `rerr`, `transport.go:3257-3258`); `*gzipReader`'s and `*cancelTimerBody`'s pass on their source's
(`transport.go:3401-3408`, `client.go:997-1003`), at its end. -/
def readEOFModel : val :=
  LamV "b" (Lam "p"
    (Pair (Val #(W64 0))
      (App (Val (GoInstruction (GoLoad go.error)))
        (App (Val (GoInstruction (GlobalVarAddr _root_.Perennial.io.EOF))) (Val #())))))

end

/-- **The interpreted record** (a notation, as `httpPredsLit`). -/
scoped notation "httpPredsInterp" => HttpPreds.mk respWriterOpq.interp respHdrsOpq.interp bodyReaderOpq.interp
  bodyFailedOpq.interp bodyStreamOpq.interp
  (respReaderChoice respReaderOpq.interp respReadAnyRaw.interp
    readEOFModel readEOFModel readEOFModel readEOFModel)
  respCloserRaw.interp netErrRaw.interp
  readErrOfRaw.interp respReadAnyRaw.interp reqRestRaw.interp reqCtxRaw.interp reqStreamRaw.interp srvHandedRaw.interp
  srvReqCtxRaw.interp muxOwn.interp transportErrRaw.interp httpCliP httpSrvP urlOf.interp transportOkRaw.interp

end http
end EtcdGrove
end Perennial
