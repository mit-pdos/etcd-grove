/- Lean-first (no Rocq counterpart).
`randomConfiguration`'s proof (kvsimple.go; its spec's file). Not yet proved.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.randomConfiguration
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.addVoter
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.addLearner
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.remove
public import Perennial.Spec.math.rand.Intn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace raft_kvsimple

open Iris Iris.BI Iris.ProofMode Net kvraft go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]
variable [go.IntoValInj GoString]
variable [kvraft_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

/-- One more step in the list of a configuration's steps. -/
theorem ccs_snoc (ps : List Loc) (chs : List ConfChangeSingleM) (q : Loc) (m : ConfChangeSingleM) :
    ([∗list] q;m ∈ ps;chs, ccsRO (GF := GF) q m) ⊢ ccsRO q m -∗
      ∃ chs' : List ConfChangeSingleM, ⌜chs'.length = chs.length + 1⌝ ∗
        [∗list] q;m ∈ ps ++ [q];chs', ccsRO q m := by
  iintro #H #Hq
  iexists chs ++ [m]
  isplitr
  · ipureintro; simp
  iapply BigSepL2.bigSepL2_snoc.2
  iframe H Hq

theorem randomConfiguration.wp_proof (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG))
    (wp_addVoter : addVoter.spec (GF := GF) (hG := hG))
    (wp_addLearner : addLearner.spec (GF := GF) (hG := hG))
    (wp_remove : remove.spec (GF := GF) (hG := hG)) :
    randomConfiguration.spec (GF := GF) (hG := hG) := by
  intro d ls Hn
  wp_start as #Hsl
  ihave #Hrand : isPkgInit (PROP := IProp GF) pkg_id.math.rand $$ []
  · iPkgInit
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  iapply wp_fupd
  try wp_auto
  wp_apply wp_Intn $$ [$Hrand] as %x %Hx
  · ipureintro; word
  try wp_auto
  rw [ite_eq_left Hx]
  have Hxl : sint.nat x < ls.length := by rw [Hlen.1]; word
  obtain ⟨a, Ha⟩ : ∃ a, ls[sint.nat x]? = some a := ⟨_, List.getElem?_eq_getElem Hxl⟩
  wp_apply wp_load_slice_index d.Replicas' _ _ _ a Hx.1 $$ [Hsl] as -
  · iframe Hsl; ipureintro; exact Ha
  ihave %Hcnn := typedPointsto_not_null $$ c
  icases typedPointsto_split _ _ _ $$ c with Hcf
  simp only [TypedPointsto.typedPointstoDef]
  icases Hcf with ⟨Hto, Hsteps, Htr, -⟩
  try wp_auto
  wp_apply wp_Intn $$ [$Hrand] as %k0 %Hk0
  · ipureintro; decide
  try wp_auto
  rw [show (zero_val github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.configuration).steps'
    = slice.nil from rfl]
  ihave HI : iprop(∃ (k : w64) (sl : GoSlice) (ps : List Loc) (chs : List ConfChangeSingleM),
      "k" ∷ k_ptr ↦ k ∗
      "Hsteps" ∷ c_ptr.[github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.configuration,
        go!"steps"] ↦ sl ∗
      "Hch" ∷ sl ↦* ps ∗ "Hcap" ∷ ownSliceCap Loc sl (DFrac.own 1) ∗
      "#Hccs" ∷ ([∗list] q;m ∈ ps;chs, ccsRO q m) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ (chs.length : Int) + sint.Z k ≤ 3⌝) $$ [k Hsteps]
  · iexists k0, slice.nil, [], []
    iframe k Hsteps
    simp only [named]
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    isplitr
    · iapply BigSepL2.bigSepL2_nil.2; itrivial
    ipureintro
    have := Hk0.2
    simp only [List.length_nil]
    constructor <;> word
  wp_for HI
  try wp_auto
  wp_if_destruct
  · have Hkpos : sint.Z (W64 0) < sint.Z k := Hif
    try wp_auto
    wp_apply wp_Intn $$ [$Hrand] as %y %Hy
    · ipureintro; word
    try wp_auto
    wp_apply wp_Intn $$ [$Hrand] as %sw %Hsw
    · ipureintro; decide
    try wp_auto
    wp_if_destruct
    · try wp_auto
      wp_apply wp_addVoter _ $$ [$Hpkg] as %q #Hq
      wp_apply wp_slice_literal (V := Loc) [q]
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_apply wp_slice_append $$ [$Hch $Hcap $Hsl1] as %sl' ⟨Hch, Hcap, -⟩
      try wp_auto
      icases ccs_snoc ps chs q _ $$ Hccs Hq with ⟨%chs', %Hchs', #Hccs'⟩
      wp_for_post
      iframe
      iexists k - W64 1, sl', ps ++ [q], chs'
      iframe
      iframe Hccs'
      ipureintro
      rw [Hchs']
      constructor <;> word
    wp_if_destruct
    · try wp_auto
      wp_apply wp_addLearner _ $$ [$Hpkg] as %q #Hq
      wp_apply wp_slice_literal (V := Loc) [q]
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_apply wp_slice_append $$ [$Hch $Hcap $Hsl1] as %sl' ⟨Hch, Hcap, -⟩
      try wp_auto
      icases ccs_snoc ps chs q _ $$ Hccs Hq with ⟨%chs', %Hchs', #Hccs'⟩
      wp_for_post
      iframe
      iexists k - W64 1, sl', ps ++ [q], chs'
      iframe
      iframe Hccs'
      ipureintro
      rw [Hchs']
      constructor <;> word
    · try wp_auto
      wp_apply wp_remove _ $$ [$Hpkg] as %q #Hq
      wp_apply wp_slice_literal (V := Loc) [q]
      isplitr
      · ipureintro; rfl
      iintro %sl1 ⟨Hsl1, -⟩
      wp_apply wp_slice_append $$ [$Hch $Hcap $Hsl1] as %sl' ⟨Hch, Hcap, -⟩
      try wp_auto
      icases ccs_snoc ps chs q _ $$ Hccs Hq with ⟨%chs', %Hchs', #Hccs'⟩
      wp_for_post
      iframe
      iexists k - W64 1, sl', ps ++ [q], chs'
      iframe
      iframe Hccs'
      ipureintro
      rw [Hchs']
      constructor <;> word
  -- the transition
  have Hk0' : sint.Z k = 0 := by
    have : ¬ sint.Z (W64 0) < sint.Z k := Hif
    word
  try wp_auto
  wp_apply wp_Intn $$ [$Hrand] as %t %Ht
  · ipureintro; decide
  try wp_auto
  ihave Hc : (c_ptr ↦ ({ to' := a, steps' := sl, transition' := W32 (sint.Z t) } :
      github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.configuration) : IProp GF)
      $$ [Hto Hsteps Htr]
  · iapply typedPointsto_combine _ _ _ Hcnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  try wp_auto
  imodintro
  iapply HΦ
  iunfold configOk
  iexists chs
  isplitr
  · ipureintro
    exact ⟨List.mem_of_getElem? Ha, by have := Hk.2; word⟩
  iunfold stepsOk
  iexists ps
  iframe Hch Hccs

end proof

end raft_kvsimple
end EtcdGrove
end Perennial
