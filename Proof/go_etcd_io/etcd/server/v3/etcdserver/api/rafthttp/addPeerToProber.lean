/- Register the suffixed peer URLs and spawn a monitor for the status
selected by the separate Status lookup. Removal may win between the two calls. -/
module

public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.String
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.monitorProbingStatus
public import Spec.github_com.xiang90.probing.AddHTTP

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : rafthttp.Assumptions]

theorem rafthttp.addPeerToProber.wp_proof
    (hAdd : probing.prober.AddHTTP.spec (GF := GF) (hG := hG))
    (hStatus : probing.prober.Status.spec (GF := GF) (hG := hG))
    (hMonitor : rafthttp.monitorProbingStatus.spec (GF := GF) (hG := hG))
    (hString : zap.String.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    rafthttp.addPeerToProber.directSpec (GF := GF) (hG := hG) := by
  intro lg p id us dq ss name h Hne Hpl Hid Hh
  wp_start as ⟨#Hdirect, #Hlg, #Hp, Hus, #Haddrs⟩
  ihave Hri : (rafthttp.rafthttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hri with ⟨-, -, -, #Hprefix, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, #Hinterval, #Hshort, #Hlong⟩
  ihave #Pz : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Pp : isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing $$ []
  · iPkgInit
  iunfold probing.proberOk at Hp
  icases Hp with ⟨%ti, -, -, -, %rt, #Hret, #Hrt⟩
  iunfold probing.newProberRet at Hret
  icases Hret with ⟨%l, %γ, %he, #Htr, #Hmu⟩
  obtain ⟨_, rfl⟩ := he
  ihave %Hul := ownSlice_len _ _ _ $$ Hus
  wp_auto
  wp_apply wp_slice_make2 (V := GoString) as %pu ⟨Hpu, Hpucap⟩
  · ipureintro; exact Hul.2
  (try wp_auto)
  -- `for i := range us { peerURLs[i] = us[i].String() }`
  rename_i iu_ptr
  irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
  ihave HF : (∃ (k iv : w64) (xs : List GoString),
      "i" ∷ i_ptr ↦ k ∗ "Hiu" ∷ iu_ptr ↦ iv ∗ "Hpu" ∷ pu ↦* xs ∗ "Hus" ∷ us ↦*{dq} ss ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z us.len ∧ xs.length = ss.length ∧
        ∀ (j : Nat) (u : GoString), j < sint.nat k → ss[j]? = some u →
          xs[j]? = some (u ++ go!"/raft/probing")⌝ : IProp GF)
    $$ [i Hiu Hpu Hus]
  · iexists W64 0, _, _
    iframe
    ipureintro
    refine ⟨by decide, Hul.2, by rw [List.length_replicate, Hul.1], fun j u hj _ => ?_⟩
    exact absurd hj (by simp)
  wp_for HF
  obtain ⟨Hk1, Hk2, Hk3, Hk4⟩ := Hk
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z us.len := ⟨Hk1, Hif⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    list_elem ss (sint.nat k) as u
    -- the range's element, loaded (unused: the body indexes `us` again)
    wp_apply (wp_load_slice_index us (sint.Z k) ss dq u Hk1) $$ [Hus] as Hus
    · iframe; ipureintro; exact Hu_lookup
    (try wp_auto)
    (try simp only [Hb, _root_.and_self, ↓reduceIte])
    wp_apply (wp_load_slice_index us (sint.Z k) ss dq u Hk1) $$ [Hus] as Hus
    · iframe; ipureintro; exact Hu_lookup
    (try wp_auto)
    ihave %Hpul := ownSlice_len $$ Hpu
    have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z pu.len := by
      constructor
      · exact Hk1
      · have : xs.length = ss.length := Hk3
        word
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index $$ [Hpu] as Hpu
    · iframe; ipureintro; constructor <;> word
    wp_for_post
    iframe
    iexists k + W64 1, k, _
    iframe
    ipureintro
    refine ⟨by word, by word, by simp [Hk3], fun j v hj hv => ?_⟩
    have hkn : sint.nat (k + W64 1) = sint.nat k + 1 := by unfold sint.nat; word
    rw [hkn] at hj
    rw [List.getElem?_set]
    by_cases hjk : sint.nat k = j
    · subst hjk
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_left_of_eq_true _ _ (eq_true (by rw [Hk3]; exact (List.getElem?_eq_some_iff.1 hv).1))]
      have : v = u := by rw [hv] at Hu_lookup; exact Option.some.inj Hu_lookup
      subst this
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hjk)]
      exact Hk4 j v (by omega) hv
  -- At loop exit every slot holds its own peer URL with the probe path.
  have hxs : xs = ss.map fun u => u ++ go!"/raft/probing" := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_map]
    cases hj : ss[j]? with
    | none =>
      have : ss.length ≤ j := List.getElem?_eq_none_iff.1 hj
      exact List.getElem?_eq_none_iff.2 (by omega)
    | some v =>
      have hjl : j < ss.length := (List.getElem?_eq_some_iff.1 hj).1
      exact Hk4 j v (by unfold sint.nat at *; word) hj
  subst xs
  (try wp_auto)
  have heq : W64 5000000000 - W64 1000000000 = W64 4000000000 := by decide
  try simp only [heq]
  wp_apply (hAdd l id pu ss rt Hne Hpl) $$ [Hpu] as %e -
  · iframe; iframe #
  wp_apply (hStatus l id) $$ [] as %v %err Hs
  · iframe #
  icases Hs with (%hne | ⟨%s, %he, #Hobs⟩)
  · cases err with
    | nil => contradiction
    | ok err =>
      wp_auto
      wp_if_destruct
      · iapply HΦ; iexact Hus
      · ihave #Hlogger := zapLoggerOrNil_ok lg (by assumption) $$ Hlg
        wp_apply hString as %f1 -
        wp_apply hError as %f2 -
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2]
        isplitr
        · ipureintro; rfl
        iintro %fsl ⟨-, -⟩
        try wp_auto
        wp_apply hWarn lg _ _ $$ []
        · iframe #
        try wp_auto
        iapply HΦ; iexact Hus
  obtain ⟨rfl, rfl⟩ := he
  wp_auto
  wp_apply wp_fork $$ []
  · try wp_auto
    wp_apply hMonitor lg s id name h _ _ Hid Hh $$ []
    · iframe #
    try wp_auto
    ipureintro; exact isPanic_intoVal _
  try wp_auto
  iapply HΦ; iexact Hus

end proof
end Perennial.EtcdGrove
