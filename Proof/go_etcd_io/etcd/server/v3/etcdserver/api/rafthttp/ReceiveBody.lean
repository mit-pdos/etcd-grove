/-
**A snapshot receive's body as a stream reader** (`receiveBody`, `transport.go`; 2026-12-28), from its `Read`
(`rafthttp.receiveBody.Read.spec`): what the envelope decoder (`readFullAt`) and `SaveDBFrom` (`http.streamReaderOk`,
`http.copyReadsOnly`) take. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.receiveBody__Read
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Codec

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode sync go_etcd_io.etcd.server.v3.etcdserver.api

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

/-- The `*receiveBody` `b` as an `io.Reader`. -/
abbrev recvBodyIface (b : Loc) : GoInterface := interface.mkOk (go.GoType.PointerType rafthttp.receiveBody.ty) #b

/-- `io.Copy` into a file only `Read`s a receive's body: it has no other method. -/
theorem recvBody_copyReadsOnly (b : Loc) : http.copyReadsOnly (GF := GF) (recvBodyIface b) := by
  intro ri h
  cases h
  have hm := fun m => go.method_set_is (t := go.GoType.PointerType rafthttp.receiveBody.ty) m
  have h1 := hm go!"WriteTo"; have h2 := hm go!"SyscallConn"
  simp only [go.methodSetLookup_cons, go.methodSetLookup_nil, gooseReduceIteDecide] at h1 h2
  refine ⟨h1, h2, ?_⟩
  show go.GoType.PointerType rafthttp.receiveBody.ty ≠ go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty
  unfold rafthttp.receiveBody.ty _root_.Perennial.io.LimitedReader.ty
  intro h
  injection h with h1
  injection h1 with h2 _
  exact absurd h2 (by decide)

/-- A receive's body keeps the stream's contract. -/
theorem recvBody_streamReaderOk (hR : rafthttp.receiveBody.Read.spec (GF := GF) (hG := hG))
    (b s : Loc) (γv γf : GName) (Sh : Qp → IProp GF) (q0 : Qp) (rd : GoInterface) (Pre Φs : List w8 → Prop)
    (e : GoInterface) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp -∗
      b.[rafthttp.receiveBody, go!"r"] ↦□ rd -∗ b.[rafthttp.receiveBody, go!"s"] ↦□ s -∗
      snapRecvOk s γv γf Sh q0 -∗
      http.streamReaderOk (GF := GF) (recvBodyIface b) (http.bodyStream rd Pre Φs) Pre Φs e := by
  iintro #Hpkg #Hbr #Hbs #Hs
  unfold http.streamReaderOk
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %r %p %xs %Ψ !> ⟨Hst, Hp, #He⟩ HΨ
  iapply (hR b s γv γf Sh q0 rd Pre Φs r p xs e) $$ [$Hst $Hp]
  · iframe #
  iintro !> %n %err ⟨%ys, %Hy, Hp, Hst, -, -⟩
  iapply HΨ
  iexists ys, xs.drop ys.length
  iframe
  isplitr
  · ipureintro
    exact ⟨by rw [show sint.nat n = (sint.Z n).toNat from rfl, Hy.1]; simp, List.length_drop .., Hy.2⟩
  iright; itrivial

/-- **`io.ReadFull` of a receive's body** (as `http.ReadFull_stream_ok` of the request's). -/
theorem recvBody_readFullAt (hR : rafthttp.receiveBody.Read.spec (GF := GF) (hG := hG))
    (b s : Loc) (γv γf : GName) (Sh : Qp → IProp GF) (q0 : Qp) (rd : GoInterface) (Pre Φs : List w8 → Prop) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp -∗
      b.[rafthttp.receiveBody, go!"r"] ↦□ rd -∗ b.[rafthttp.receiveBody, go!"s"] ↦□ s -∗
      snapRecvOk s γv γf Sh q0 -∗
      readFullAt (GF := GF) (recvBodyIface b) (http.bodyStream rd Pre Φs) (fun rs => iprop(⌜Pre rs⌝)) := by
  iintro #Hpkg #Hbr #Hbs #Hsr
  unfold readFullAt
  iintro !> %p %xs %r %Φ !> ⟨Hp, Hs⟩ HΦ
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave Hi := _root_.Perennial.io.isInit_access $$ Hio
  unfold _root_.Perennial.io.isInit
  iNamed Hi
  iunfold _root_.Perennial.errors.newVar at HEOF HErrUnexpectedEOF
  icases HEOF with ⟨%xe, #He, -⟩
  icases HErrUnexpectedEOF with ⟨%xu, #Hu, #_, #HuM⟩
  ihave #Hrd : _root_.Perennial.io.readerOk ⟨go.GoType.PointerType rafthttp.receiveBody.ty, #b⟩ (fun _ _ => True)
      (http.bodyStream rd Pre Φs) (fun _ e => http.errStrOk e) $$ []
  · unfold _root_.Perennial.io.readerOk
    iintro !> %r' %p' %xs' %Ψ !> ⟨-, Hs', Hp'⟩ HΨ
    ihave %Hl0 := ownSlice_len _ _ _ $$ Hp'
    iapply (hR b s γv γf Sh q0 rd Pre Φs r' p' xs' _) $$ [$Hs' $Hp']
    · iframe #; unfold http.ioEOF; iexact He
    iintro !> %n %err ⟨%ys, %Hy, Hp', Hs', #Herr, %Hpt⟩
    ihave %Hl1 := ownSlice_len _ _ _ $$ Hp'
    iapply HΨ
    iexists ys
    iframe Hp' Hs'
    isplitr
    · ipureintro
      refine ⟨Hy.1, ?_⟩
      have := Hl1.1
      rw [List.length_append, List.length_drop, ← Hl0.1] at this
      omega
    isplitr
    · unfold _root_.Perennial.io.errAt
      cases err with
      | nil => ileft; ipureintro; rfl
      | ok ei => iright; imodintro; iexact Herr
    · ipureintro; exact Hpt
  wp_apply (_root_.Perennial.io.wp_ReadFull ⟨go.GoType.PointerType rafthttp.receiveBody.ty, #b⟩ (fun _ _ => True)
      (http.bodyStream rd Pre Φs) (fun _ e => http.errStrOk e) r p xs _ _) $$ [Hs Hp]
    as %n %err ⟨%ys, %Hys, Hp, Hs, #Hres⟩
  · iframe Hrd He Hu Hp Hs
    ipureintro; intro _ _; trivial
  ihave %HPre : ⌜Pre (r ++ ys)⌝ $$ [Hs]
  · iunfold http.bodyStream at Hs; icases Hs with ⟨-, %h⟩; ipureintro; exact h.1
  iapply HΦ
  iexists ys
  iframe Hp Hs
  isplitr
  · imodintro; ipureintro; exact HPre
  unfold _root_.Perennial.io.readFullRes
  icases Hres with (%Hok | ⟨%e, %He', #HE⟩)
  · isplitr
    · ipureintro; exact ⟨Hys.1, Hys.2, fun _ => Hok.1⟩
    rw [Hok.2]; iapply http.errStrOk_nil
  · by_cases h : e = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe ∧ ys ≠ []
    · rw [He'.2.2.1 h]
      isplitr
      · ipureintro; exact ⟨Hys.1, Hys.2, fun h => by cases h⟩
      iapply errorString_errStrOk xu go!"unexpected EOF" $$ HuM
    · rw [He'.2.2.2 h]
      isplitr
      · ipureintro; exact ⟨Hys.1, Hys.2, fun h' => absurd h' He'.2.1⟩
      iexact HE

end lemmas

end EtcdGrove
end Perennial
