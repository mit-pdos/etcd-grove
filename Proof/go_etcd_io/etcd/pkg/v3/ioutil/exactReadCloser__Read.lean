/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/ioutil/exactReadCloser__Read.lean`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.ioutil.exactReadCloser__Read
public import Perennial.Spec.sync.atomic.Int64__Add
public import Proof.io.PipeEnds

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

theorem ioutil.exactReadCloser.Read.wp_proof
    (hAdd : _root_.Perennial.sync.atomic.Int64.Add.spec (GF := GF) (hG := hG)) :
    ioutil.exactReadCloser.Read.spec (GF := GF) (hG := hG) := by
  intro l ri total γ size image S e r p xs hsz
  wp_start as ⟨#Hl, #Hstream, #Hbound, #He, Hg, HS, Hp⟩
  iunfold ioutil.isExact at Hl
  icases Hl with ⟨#Hrc, #Htot, #Hinv⟩
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave Hi : (ioutil.ioutilInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, #Hshort⟩
  -- `io.EOF` is neither `nil` nor `ErrShortRead`
  ihave #HEOF := _root_.Perennial.io.eof_of_init $$ Hio
  ihave #Hs := Hshort
  ihave #HE := HEOF
  iunfold _root_.Perennial.errors.newVar at Hs HE
  icases Hs with ⟨%y, #Hsg, -, #HM⟩
  icases HE with ⟨%x, #Heg, -, -⟩
  ihave %hne := _root_.Perennial.errors.newVar_ne _ _ _ _ (by decide) _ _ $$ HEOF Hshort He Hsg
  icombine He Heg gives %hx
  have hnil : e ≠ GoInterface.nil := by rw [hx]; simp [interface.mkOk]
  iclear Heg
  ihave #Hsok := http.errorString_errStrOk y _ $$ HM
  iunfold io.exactStream at Hstream
  wp_auto
  wp_apply Hstream $$ [$HS $Hp] as %n %err ⟨%ys, %hy, #Herr, Hp, HS⟩
  obtain ⟨hn, hle, hnone⟩ := hy
  ihave %hb := Hbound $$ HS
  obtain ⟨hb, himg⟩ := hb
  rw [List.length_append] at hb himg
  (try wp_auto)
  wp_apply_core hAdd _ n $$ [] [-]
  · iPkgInit
  iinv Hinv with ⟨%v, >Ha, >Hg'⟩ Hclose
  all_goals (try exact (fun _ _ => CoPset.mem_full))
  iunfold ioutil.exactCount at Hg
  ihave %hv := ghostVar_agree _ _ _ _ _ $$ Hg Hg'
  subst hv
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑ioutil.exactN from Std.LawfulSet.empty_subset)
  iintro Hcl2
  inext
  iexists _
  iframe Ha
  iintro Ha
  imod Hcl2 with -
  have hcnt : W64 (r.length : Int) + n = W64 ((r ++ ys).length : Int) := by
    rw [List.length_append]; word
  rw [hcnt]
  imod ghostVar_update_halves (W64 ((r ++ ys).length : Int)) γ _ _ $$ Hg Hg' with ⟨Hg, Hg'⟩
  imod Hclose $$ [Ha Hg'] with -
  · inext; iexists _; iframe Ha Hg'
  imodintro
  have hbr : sint.Z (W64 ((r ++ ys).length : Int)) = r.length + ys.length := by
    rw [List.length_append]; word
  ihave Hg : ioutil.exactCount γ (r ++ ys) $$ [Hg]
  · unfold ioutil.exactCount; iexact Hg
  wp_auto
  wp_if_destruct
  · -- `br > e.totalBytes`: `rc` never delivers more
    exfalso; omega
  -- what `(n, err)` says when it is returned
  have hlast : (sint.Z n = 0 → size ≤ r.length + ys.length) → err = e → image (r ++ ys) := by
    intro h he
    have hys := hnone (by rw [he]; exact hnil)
    subst hys
    exact himg (h (by simpa using hn))
  wp_if_destruct
  · wp_if_destruct
    · -- `br < e.totalBytes && n == 0`: `ErrShortRead`
      have hys : ys = [] := List.eq_nil_of_length_eq_zero (by word)
      subst hys
      iapply HΦ
      iexists []
      iframe Hp Hg HS
      isplitr
      · ipureintro
        exact ⟨rfl, Nat.zero_le _, fun h => absurd h.symm hne⟩
      · ihave #Hre := io.PipeExact.readErr_errStrOk _ $$ Hsok
        iunfold io.PipeExact.readErr at Hre
        iunfold io.errAt at Hre
        unfold io.errAt
        iexact Hre
    · iapply HΦ
      iexists ys
      iframe Hp Hg HS Herr
      ipureintro
      exact ⟨hn, hle, hlast (fun h => by exfalso; word)⟩
  · iapply HΦ
    iexists ys
    iframe Hp Hg HS Herr
    ipureintro
    exact ⟨hn, hle, hlast (fun _ => by omega)⟩

end proof

end EtcdGrove
end Perennial
