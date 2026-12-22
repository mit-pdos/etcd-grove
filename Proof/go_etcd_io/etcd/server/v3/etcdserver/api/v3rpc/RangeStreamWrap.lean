/-
Lean-first (no Rocq counterpart).

# The wrapped server end as `RangeStream`'s server code sees it (#101 item 7)

`kvServer.RangeStream` and `EtcdServer.RangeStream` see their stream `rs` through two contracts:
its `Context()` returns the stream's context (`rangeStreamCtx rs ctx`), and its `Send` meets a
contract `Ψ`/`Ξ` (`v3rpc.streamSendOk rs Ψ Ξ`, and `rangeSendOk rs Ψ Ξ`, the same). Both follow from
the wrapped server end the generated handler passes (`srvStreamIs`, `_KV_RangeStream_Handler`), for any
messages: `Context` is the end's, at its context `ci`; `Send` is the end's, for a `Ψ resp` that gives
the sender's token at some `L`, the message `Rep.send resp m` with the server's content `Dn L.length m`,
and turns the end's outcome into `Ξ resp err` (`streamSendOk_of_srvStreamIs`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcStream
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RangeStreamDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section wrap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The wrapped end's `Context()`** returns its context `ci` (`rangeStreamCtx`). -/
theorem rangeStreamCtx_of_srvStreamIs {Req Rep : StreamMsg GF} (st : GoInterface) (γ : StreamNames)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) :
    srvStreamIs st γ Req Rep Up Dn ci cd ⊢ rangeStreamCtx st ci := by
  iintro #H
  iunfold srvStreamIs at H
  icases H with ⟨%si, %Hst, -, -, #HCtx, -⟩
  iunfold rangeStreamCtx
  iexists si
  isplitr
  · ipureintro; exact Hst
  iexact HCtx

/-- **The wrapped end's `Send`** meets a contract `Ψ`/`Ξ` (`v3rpc.streamSendOk`) when `Ψ resp` gives
the sender's token at some `L`, the message `Rep.send resp m` with the server's content `Dn L.length m`,
and a way to turn the end's outcome (sent: the token at `L ++ [m]`; or a status error, the token at
`L` or `L ++ [m]`) into `Ξ resp err`. -/
theorem streamSendOk_of_srvStreamIs {Req Rep : StreamMsg GF} (st : GoInterface) (γ : StreamNames)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (Ψ : Loc → IProp GF) (Ξ : Loc → GoInterface → IProp GF) :
    srvStreamIs st γ Req Rep Up Dn ci cd ∗
      □ (∀ resp : Loc, Ψ resp -∗ ∃ (L : List Rep.M) (m : Rep.M),
          srvSendTok (Rep := Rep) γ L ∗ Rep.send resp m ∗ Dn L.length m ∗
          ∀ err : GoInterface,
            ((⌜err = GoInterface.nil⌝ ∗ srvSendTok (Rep := Rep) γ (L ++ [m])) ∨
             (⌜err ≠ GoInterface.nil⌝ ∗ streamErr err ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
               ∃ L' : List Rep.M, ⌜L' = L ∨ L' = L ++ [m]⌝ ∗ srvSendTok (Rep := Rep) γ L')) -∗
            Ξ resp err) ⊢
    v3rpc.streamSendOk st Ψ Ξ := by
  iintro ⟨#H, #Hk⟩
  iunfold srvStreamIs at H
  icases H with ⟨%si, %Hst, -, #HSend, -⟩
  iunfold v3rpc.streamSendOk
  iexists si
  isplitr
  · ipureintro; exact Hst
  iintro %resp %Φ !> HΨ HΦ
  icases Hk $$ %resp HΨ with ⟨%L, %m, Htok, Hm, HDn, HΞ⟩
  iapply HSend $$ %L %resp %m [Htok Hm HDn]
  · iframe
  iintro !> %err Hout
  iapply HΦ
  iapply HΞ
  icases Hout with (H1 | ⟨-, H2⟩)
  · ileft; iexact H1
  · iright; iexact H2

/-- `rangeSendOk` is `v3rpc.streamSendOk` (the same contract on a stream's `Send`). -/
theorem rangeSendOk_iff_streamSendOk (rs : GoInterface) (Ψ : Loc → IProp GF)
    (Ξ : Loc → GoInterface → IProp GF) :
    rangeSendOk (GF := GF) rs Ψ Ξ ⊣⊢ v3rpc.streamSendOk rs Ψ Ξ := .rfl

/-- **The wrapped end's `Send`** meets a contract `Ψ`/`Ξ` (`rangeSendOk`), as
`streamSendOk_of_srvStreamIs`. -/
theorem rangeSendOk_of_srvStreamIs {Req Rep : StreamMsg GF} (st : GoInterface) (γ : StreamNames)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (Ψ : Loc → IProp GF) (Ξ : Loc → GoInterface → IProp GF) :
    srvStreamIs st γ Req Rep Up Dn ci cd ∗
      □ (∀ resp : Loc, Ψ resp -∗ ∃ (L : List Rep.M) (m : Rep.M),
          srvSendTok (Rep := Rep) γ L ∗ Rep.send resp m ∗ Dn L.length m ∗
          ∀ err : GoInterface,
            ((⌜err = GoInterface.nil⌝ ∗ srvSendTok (Rep := Rep) γ (L ++ [m])) ∨
             (⌜err ≠ GoInterface.nil⌝ ∗ streamErr err ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ∗
               ∃ L' : List Rep.M, ⌜L' = L ∨ L' = L ++ [m]⌝ ∗ srvSendTok (Rep := Rep) γ L')) -∗
            Ξ resp err) ⊢
    rangeSendOk st Ψ Ξ := by
  exact (streamSendOk_of_srvStreamIs st γ Up Dn ci cd Ψ Ξ).trans
    (rangeSendOk_iff_streamSendOk st Ψ Ξ).2

end wrap

end EtcdGrove
end Perennial
