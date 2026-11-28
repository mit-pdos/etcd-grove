/-
**A digest reader is a stream reader** (pr-nocrash/etcd-22953): `snapshotDigestReader.Read.spec` read
as the HTTP boundary's stream contract (`http.streamReaderOk`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.snapshotDigestReader__Read

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The digest reader at `d`, as an `io.Reader`, reads by the stream contract from its state and
`F`. -/
theorem digest_streamReaderOk (hRead : rafthttp.snapshotDigestReader.Read.spec (GF := GF) (hG := hG))
    (d : Loc) (Src : List w8 → IProp GF) (F : IProp GF) (Pre Φ : List w8 → Prop) (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ⊢
      http.streamReaderOk (interface.mkOk (go.GoType.PointerType rafthttp.snapshotDigestReader.ty) #d)
        (fun r => iprop(digestOwn d Src F Pre Φ e r ∗ F)) Pre Φ e := by
  iintro #Hpkg
  unfold http.streamReaderOk
  iexists ⟨go.GoType.PointerType rafthttp.snapshotDigestReader.ty, #d⟩
  isplitr
  · ipureintro; rfl
  iintro !> %r %p %xs %Ψ !> ⟨⟨Hd, HF⟩, Hp, #He⟩ HΨ
  iapply (hRead d Src F Pre Φ e r p xs) $$ [$Hd $HF $Hp]
  · iframe #
  iintro !> %n %err ⟨%ys, %zs, %Hy, Hp, Hd, HF⟩
  iapply HΨ
  iexists ys, zs
  dsimp only
  iframe Hp Hd HF
  ipureintro; exact Hy

end lemmas

end EtcdGrove
end Perennial
