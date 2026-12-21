/-
Proof of `Spec/go_etcd_io/etcd/client/v3/concurrency/Mutex__Unlock.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.concurrency.Contender
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Mutex__Unlock
public import Spec.go_etcd_io.etcd.client.v3.concurrency.Session__Client
public import Proof.go_etcd_io.etcd.client.v3.concurrency.InvMutexLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

theorem Mutex.Unlock.wp_proof_at (C : Loc → GoString → IProp GF) [∀ cl pfx, Persistent (C cl pfx)]
    (getOps : ∀ cl pfx, C cl pfx ⊢ contenderOps cl pfx)
    (hCl : Session.Client.spec (GF := GF) (hG := hG)) :
    Mutex.Unlock.specAt (GF := GF) (hG := hG) C := by
  intro m s γ client id pfx st ctx cs lo
  wp_start as ⟨Hlt, #Hm, Hst, #Hctx, #HctxC, #Hlo⟩
  ihave #Hm' := Hm
  iunfold isMutex at Hm'
  icases Hm' with ⟨#Hms, #Hmpfx, ⟨%Hpfx, %Hpl⟩, #Hsess, #Hcl⟩
  ihave Hci : (concurrencyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hci with ⟨-, -, ⟨%eL, #HeL⟩, -⟩
  unfold mutexState
  icases Hst with ⟨Hk, Hrv, Hh, %Hkl⟩
  wp_auto
  wp_if_destruct
  · -- myKey == ""
    iapply HΦ
    iframe Hlt
    iright; ileft
    isplitr
    · unfold isPkgErr; iframe HeL; ipureintro; simp
    iframe
    ipureintro
    refine ⟨Hkl, ?_⟩; left; simpa using Hif
  wp_if_destruct
  · -- myRev <= 0
    iapply HΦ
    iframe Hlt
    iright; ileft
    isplitr
    · unfold isPkgErr; iframe HeL; ipureintro; simp
    iframe
    ipureintro
    refine ⟨Hkl, ?_⟩; right; left; simpa using Hif
  wp_if_destruct
  · -- myKey == "\x00"
    iapply HΦ
    iframe Hlt
    iright; ileft
    isplitr
    · unfold isPkgErr; iframe HeL; ipureintro; simp
    iframe
    ipureintro
    refine ⟨Hkl, ?_⟩; right; right; simpa using Hif
  rename_i Hk0 Hr0
  have Hnk : ¬ st.noKey := by
    unfold MutexSt.noKey
    have : sint.Z (W64 0) = 0 := by decide
    rw [this] at Hr0
    rintro (h | h | h)
    · exact Hk0 h
    · exact Hr0 h
    · exact Hif h
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_apply strings.wp_HasPrefix st.key pfx $$ [$Hstr]
  wp_if_destruct
  · wp_apply hCl s γ client id $$ [$Hpkg $Hsess]
    ihave Hops := getOps client pfx $$ Hcl
    iunfold contenderOps at Hops
    icases Hops with ⟨%kv, %cctx, %ccs, #HKV, -, -, -, -, -, #HDel⟩
    wp_auto
    ihave #Hnil := optsAt_nil (GF := GF)
    iunfold isContenderDeleteKV at HDel
    wp_apply HDel $$ %ctx %cs %st.key %slice.nil %([] : List (OpFull → OpFull)) %lo [$Hlt $Hctx $HctxC $Hnil $Hlo] as %dresp %derr ⟨Hlt, #Hd⟩
    · (try iframe Hlt)
      ipureintro
      refine ⟨deleteOp_not_panics st.key, ?_⟩
      rw [(deleteOp_fields st.key).1, (deleteOp_fields st.key).2]
      exact ⟨keyRangeUnder_key pfx st.key Hif, rfl, deleteOp_size Hkl⟩
    iunfold deleteResult at Hd
    icases Hd with (%Hne | ⟨%Heq, %r', %s', #Hr', %Hd, #Hts⟩)
    · obtain ⟨e, rfl⟩ : ∃ e, derr = GoInterface.ok e := by
        cases derr with
        | nil => exact absurd rfl Hne
        | ok e => exact ⟨e, rfl⟩
      wp_auto
      iapply HΦ
      iframe Hlt
      iright; iright
      isplitr
      · ipureintro; exact Hne
      iframe
      ipureintro; exact Hkl
    subst Heq
    ihave #Habs := deleteTxn_absent pfx st.key r' s' $$ Hts
    wp_auto
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists r'
    simp only [MutexSt.released]
    iframe
    iframe Hr' Habs
    ipureintro
    exact ⟨by decide, Hnk, Hif, Hd.1⟩
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_apply _root_.Perennial.fmt.wp_Errorf_argsWf _ _ _ ?wf $$ [$Hsl] as %e -
  case wf =>
    rw [show sint.nat (W64 (0 + 1)) = 1 by rfl]
    simp only [List.set_cons_succ, List.set_cons_zero]
    exact .cons_string _ _ (.cons_string _ _ .nil)
  iapply HΦ
  iframe Hlt
  iright; iright
  iframe
  ipureintro; exact ⟨by simp, Hkl⟩

theorem Mutex.Unlock.wp_proof (hCl : Session.Client.spec (GF := GF) (hG := hG)) :
    Mutex.Unlock.spec (GF := GF) (hG := hG) :=
  Mutex.Unlock.wp_proof_at isEtcdMutexClient contenderOps_full
    hCl

end proof

end concurrency
end EtcdGrove
end Perennial
