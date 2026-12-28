/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/receiveBody__Read.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.receiveBody__Read

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode sync go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

theorem rafthttp.receiveBody.Read.wp_proof (hBR : http.bodyStreamRead_spec (GF := GF)) :
    rafthttp.receiveBody.Read.spec (GF := GF) (hG := hG) := by
  intro b s γv γf Sh q0 rd Pre Φs r p xs e
  wp_start as ⟨#Hbr, #Hbs, #Hs, Hst, Hp, #He⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  iunfold snapRecvOk at Hs
  icases Hs with ⟨⟨%γm, #Hmu⟩, #Hsp⟩
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HP⟩
  iunfold recvLockP at HP
  icases HP with ⟨%st, Hstp, Hrun, Hf, Hrest⟩
  (try wp_auto)
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk Hstp Hrun Hf Hrest]
  · inext; iunfold recvLockP; iexists st; iframe
  (try wp_auto)
  cases st with
  | true =>
    ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.rafthttpInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hri with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, 
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hnew, #Hcell⟩
    ihave #Heof := io.eof_of_init $$ Hio
    iunfold EtcdGrove.errorsNewVar at Hnew
    icases Hnew with ⟨%x, #Hx, #HxM⟩
    simp only [EtcdGrove.errVarCells, EtcdGrove.errVarCell] at *
    icases Hcell with ⟨⟨%x', #Hx', #Hxc⟩, -⟩
    icombine Hx Hx' gives %hxx
    have hxx' : x = x' := by injection hxx with h1; injection h1 with _ h1; exact go.intoVal_inj (V := Loc) h1
    subst hxx'
    iunfold EtcdGrove.errStrCell at Hxc
    iunfold _root_.Perennial.errors.newVar at Heof
    icases Heof with ⟨%xe, #Hxe, #Hxec, -⟩
    ihave %Hxne := _root_.Perennial.errors.errorString_ne x xe _ _ (by decide) $$ Hxc Hxec
    iunfold http.ioEOF at He
    icombine He Hxe gives %Hee
    have Hne : interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x ≠ e := by
      rw [Hee]; intro h; injection h with h1; injection h1 with _ h1; exact Hxne (go.intoVal_inj (V := Loc) h1)
    (try wp_auto)
    iapply HΦ
    iexists []
    simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
    ihave %HPre : ⌜Pre r⌝ $$ [Hst]
    · iunfold http.bodyStream at Hst; icases Hst with ⟨-, %h⟩; ipureintro; exact h.1
    iframe Hst Hp
    isplitr
    · ipureintro; exact ⟨rfl, HPre, fun h => absurd h Hne⟩
    isplitr
    · iapply http.errorString_errStrOk x _ $$ HxM
    ipureintro
    intro ii T h _
    cases h
    exact ⟨x, rfl⟩
  | false =>
    (try wp_auto)
    ihave %Hrd : ⌜rd ≠ GoInterface.nil⌝ $$ [Hst]
    · iunfold http.bodyStream at Hst; icases Hst with ⟨-, %h⟩; ipureintro; exact h.2.1
    cases rd with
    | nil => exact absurd rfl Hrd
    | ok ri =>
      (try wp_auto)
      wp_apply (hBR _ ri Pre Φs r p xs e rfl) $$ [$Hst $Hp $He] as %n %err Hres
      (try wp_auto)
      iapply HΦ $$ Hres

end proof

end EtcdGrove
end Perennial
