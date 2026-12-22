/-
`Model()` and `newGen` (kit.go), proved over the real code (notes/dsv-hraft.md, S5e, "Appends"):
`Model()` meets the list of appends' porcupine model spec `regS` (`ModelDefs.lean`: `wp_step` and the pure
simulation `sim_step`, `ModelSet.lean`); `newGen(nc)` gives a generator of the kit's inputs (its counters
behind one invariant each, `genN`).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ModelDefs
public import Hraft.Spec.github_com.hashicorp.raft.examples.hraftnet.opID
public import Perennial.Proof.sync.atomic.Link
public import Perennial.Proof.github_com.goose_lang.primitive.RandomUint64

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

namespace github_com.hashicorp.raft.examples.hraftnet

open EtcdGrove EtcdGrove.linkv github_com.mit_pdos.etcd_grove.examples.lib.remote

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [bvi : go.BasicIntoValInj]

local notation "kpkg" => pkg_id.github_com.hashicorp.raft.examples.hraftnet

set_option goose.wp.extras true

/-- `W64` is injective below `2 ^ 63`. -/
theorem W64_nat_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (h : (W64 (a : Int) : w64) = W64 (b : Int)) : a = b := by
  have h1 : uint.Z (W64 (a : Int)) = a := by word
  have h2 : uint.Z (W64 (b : Int)) = b := by word
  rw [h] at h1
  omega

/-- **Go keeps a pending append's input**: `pendG` is injective on pending puts whose `At` is below
`2 ^ 63` (a put's input is its element's, `put_inj`). -/
theorem pendG_list_inj : ∀ (P P' : List PendA), (∀ x ∈ P, x.1.1.1 = true ∧ x.2 < 2 ^ 63) →
    (∀ x ∈ P', x.1.1.1 = true ∧ x.2 < 2 ^ 63) → P.map pendG = P'.map pendG → P = P'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: P, y :: P', hP, hP', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hxy, hr⟩ := h
    have hx := hP x List.mem_cons_self
    have hy := hP' y List.mem_cons_self
    simp only [pendG, pend.mk.injEq] at hxy
    have h1 : x.1 = y.1 := put_inj hx.1 hy.1 hxy.1
    have h2 : x.2 = y.2 := W64_nat_inj hx.2 hy.2 hxy.2
    rw [Prod.ext h1 h2, pendG_list_inj P P' (fun z hz => hP z (List.mem_cons_of_mem _ hz))
      (fun z hz => hP' z (List.mem_cons_of_mem _ hz)) hr]

theorem Model.wp_proof : Model.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  wp_func_lits
  wp_auto
  iapply HΦ
  unfold isModel isEqHash
  simp only
  isplitr
  · ipureintro; trivial
  isplitr
  · -- Init
    unfold initSpec
    iintro !> %Φ' _ HΦ'
    wp_auto
    iapply HΦ'
    unfold regS regRep
    iexists slice.nil, slice.nil, [], []
    isplitr
    · ipureintro
      exact ⟨rfl, sim_init, goInv_init⟩
    isplitr
    · iapply ownSlice_nil
    · rw [List.map_nil]; iapply ownSlice_nil
  isplitr
  · -- Step
    iright
    isplitr
    · ipureintro; exact ⟨trivial, nofun⟩
    unfold stepSpec
    iintro %k %v %s %i %o
    iintro !> %Φ' Hpre HΦ'
    simp only [regS, regS0]
    icases Hpre with ⟨%Hk, Hrep, %Hio⟩
    obtain ⟨⟨x, rfl⟩, u, f, w, rfl⟩ := Hio
    unfold regRep
    icases Hrep with ⟨%lsl, %psl, %L, %P, %Hr, #Hl, #Hp⟩
    obtain ⟨rfl, hsim, hinv⟩ := Hr
    have hb : L.length + P.length < 2 ^ 60 := by have := hinv.2.2.2.2; omega
    have hAt : ∀ x ∈ P, x.2 ≤ L.length := fun x hx => (hinv.1 x hx).2
    rw [inV_inOf]
    unfold outVal
    wp_auto
    wp_apply (step.wp_proof lsl psl L P hb hAt x u f w) as %ok %s' Hpost
    · iframe #
    rw [← inV_inOf, show (interface.mkOk Out.ty #(Out.mk u f w.1) : GoInterface) = outVal u f w.1
      from rfl]
    have hpm := pM_step regB regDec s _ x _ (regDec_box x u f w)
    obtain ⟨hs1, hs2⟩ := sim_step hsim hinv Hk x (decAns u f w)
    unfold goStepPost
    icases Hpost with ⟨%Hok, Hpost⟩
    iapply HΦ'
    isplitr
    · iexists lsl, psl, L, P
      isplitr
      · ipureintro; exact ⟨rfl, hsim, hinv⟩
      iframe #
    isplitr
    · ipureintro; rw [hpm, hs1, Hok]
    · unfold github_com.anishathalye.porcupine.stepPost
      dsimp only
      rw [hpm]
      cases hst : (pSeq regB).step s (x, decAns u f w) with
      | none => itrivial
      | some S' =>
        dsimp only
        have hsome : ok = true := by rw [Hok, ← hs1, hst]; rfl
        subst hsome
        simp only [ite_true]
        icases Hpost with ⟨%lsl', %psl', %L', %P', %Hr, #Hl', #Hp'⟩
        obtain ⟨rfl, hg⟩ := Hr
        iexists lsl', psl', L', P'
        isplitr
        · ipureintro; exact ⟨rfl, hs2 L' P' S' hg hst, goStep_ok hinv hg⟩
        iframe #
  isplitr
  · ipureintro; nofun
  isplitr
  · -- Equal: exact (the Go state determines the set, `Sim`)
    unfold equalSpec
    iintro %k %j %v %w %s %t
    iintro !> %Φ' Hpre HΦ'
    simp only [regS]
    icases Hpre with ⟨H1, H2⟩
    unfold regRep
    icases H1 with ⟨%lsl, %psl, %L, %P, %Hr, #Hl, #Hp⟩
    icases H2 with ⟨%lsl', %psl', %L', %P', %Hr', #Hl', #Hp'⟩
    obtain ⟨rfl, hsim, hinv⟩ := Hr
    obtain ⟨rfl, hsim', hinv'⟩ := Hr'
    ihave %HlL := ownSlice_len _ _ _ $$ Hl
    ihave %HlL' := ownSlice_len _ _ _ $$ Hl'
    wp_auto
    wp_apply (equal.wp_proof lsl psl lsl' psl' L L' (P.map pendG) (P'.map pendG)) as %b %Hb
    · iframe #
    iapply HΦ'
    isplitr
    · iexists lsl, psl, L, P
      iframe #
      ipureintro; exact ⟨rfl, hsim, hinv⟩
    isplitr
    · iexists lsl', psl', L', P'
      iframe #
      ipureintro; exact ⟨rfl, hsim', hinv'⟩
    ipureintro
    intro hb
    obtain ⟨hL, hQ⟩ := Hb hb
    subst hL
    have hLb : L.length < 2 ^ 63 := by have := HlL.1; have := HlL.2; word
    have hP : P = P' := pendG_list_inj P P'
      (fun x hx => ⟨(hinv.1 x hx).1, by have := (hinv.1 x hx).2; omega⟩)
      (fun x hx => ⟨(hinv'.1 x hx).1, by have := (hinv'.1 x hx).2; omega⟩) hQ
    subst hP
    funext c
    exact propext ((hsim c).trans (hsim' c).symm)
  ileft
  ipureintro; trivial

/-- The namespace of `newGen`'s counters' invariants. -/
def genN : Namespace := nroot.@"hraftgen"

/-- `newGen`'s write: an 8-byte element, way 0. -/
theorem genPut_ok (v : GoString) (hv : v.length = 8) : HInOk (true, W64 0, v) :=
  ⟨by simp only; decide, by simp only; omega, fun _ => ⟨hv, rfl⟩⟩

/-- `newGen`'s read: a way below 3. -/
theorem genGet_ok (r : w64) : HInOk (false, r / W64 2 % W64 3, []) :=
  ⟨by simp only; word, by simp, nofun⟩

theorem newGen.wp_proof (wp_opID : opID.spec (GF := GF) (hG := hG)) :
    newGen.spec (GF := GF) (hG := hG) := by
  intro nc hnc0 hnc
  wp_start
  wp_auto
  wp_apply wp_slice_make2 (V := Loc) $$ [] as %ctr ⟨Hc, -⟩
  · ipureintro; word
  ihave %Hcl := ownSlice_len _ _ _ $$ Hc
  ihave HI : (∃ (i : w64) (ls : List Loc), "i" ∷ i_ptr ↦ i ∗
      "Hc" ∷ ctr ↦* (ls ++ List.replicate (uint.nat nc - uint.nat i) (zero_val Loc)) ∗
      "Hls" ∷ ([∗list] l ∈ ls, inv genN (∃ v, sync.atomic.ownUint64 l (DFrac.own 1) v)) ∗
      "%Hi" ∷ ⌜ls.length = uint.nat i ∧ uint.nat i ≤ uint.nat nc⌝ : IProp GF) $$ [i Hc]
  · iexists W64 0, []
    rw [show uint.nat (W64 0) = 0 from rfl, Nat.sub_zero, List.nil_append,
      show uint.nat nc = sint.nat nc by word]
    iframe
    isplitr
    · iapply BigSepL.bigSepL_nil.2; itrivial
    ipureintro; exact ⟨rfl, by omega⟩
  wp_for HI
  try wp_auto
  by_cases Hif : uint.Z i < uint.Z nc
  · rw [decide_eq_true Hif]
    simp only [↓reduceIte]
    wp_auto
    have hi : uint.Z i < uint.Z nc := Hif
    have hcn : sint.Z ctr.len = uint.Z nc := by
      have := Hcl.1; rw [List.length_replicate] at this; word
    imod inv_alloc genN ⊤ iprop(∃ v, sync.atomic.ownUint64 «$r0_ptr» (DFrac.own 1) v)
      $$ [«$r0»] with #Hinv
    · inext
      iexists W64 0
      rw [sync.atomic.ownUint64_unseal]
      unfold sync.atomic.ownUint64Def
      rw [show ({ «_#0'» := zero_val _, «_#1'» := zero_val _, v' := W64 0 } : sync.atomic.Uint64) =
        zero_val sync.atomic.Uint64 from rfl]
      iexact «$r0»
    rw [ite_eq_left (show 0 ≤ sint.Z i ∧ sint.Z i < sint.Z ctr.len by constructor <;> word)]
    wp_apply wp_store_slice_index ctr (sint.Z i) _ «$r0_ptr» $$ [Hc] as Hc
    · iframe Hc; ipureintro; simp only [List.length_append, List.length_replicate]; word
    ihave Hls := (BigSepL.bigSepL_snoc (PROP := IProp GF) (l := ls) (x := «$r0_ptr»)
      (Φ := fun _ l => iprop(inv genN (∃ v, sync.atomic.ownUint64 l (DFrac.own 1) v)))).2 $$ [Hls Hinv]
    · iframe Hls; iexact Hinv
    wp_for_post
    iframe
    iexists i + W64 1, ls ++ [«$r0_ptr»]
    have hm : uint.nat nc - uint.nat i = (uint.nat nc - uint.nat (i + W64 1)) + 1 := by word
    rw [show (sint.Z i).toNat = ls.length by rw [Hi.1]; word, hm, List.replicate_succ,
      List.set_append_right _ _ (by omega), Nat.sub_self, List.set_cons_zero, List.append_assoc,
      List.singleton_append]
    iframe
    ipureintro; constructor
    · simp only [List.length_append, List.length_singleton, Hi.1]; word
    · word
  · rw [decide_eq_false Hif]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hn : uint.nat nc - uint.nat i = 0 := by word
    rw [hn, List.replicate_zero, List.append_nil]
    iapply fupd_wp
    imod ownSlice_persist _ _ _ $$ Hc with #Hc
    imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ ctr with #ctr
    imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ nc with #nc
    icases Hls with #Hls
    imodintro
    wp_auto
    iapply HΦ
    unfold EtcdGrove.lintest.genSpec
    iintro %cid
    wp_start as %hid
    wp_auto
    wp_apply github_com.goose_lang.primitive.RandomUint64.wp_proof as %r -
    wp_if_destruct
    · rw [if_neg (show ¬ uint.Z nc = 0 by omega)]
      wp_auto
      have hcn : sint.Z ctr.len = uint.Z nc := by
        have := Hcl.1; rw [List.length_replicate] at this; word
      have hm : uint.Z (cid % nc) < uint.Z nc := by
        have h1 : (cid % nc).toNat = cid.toNat % nc.toNat := BitVec.toNat_umod
        have h2 : cid.toNat % nc.toNat < nc.toNat := Nat.mod_lt _ (by simp only [uint.Z] at hnc0; omega)
        simp only [uint.Z]; omega
      have hms : sint.Z (cid % nc) = uint.Z (cid % nc) := by word
      rw [ite_eq_left (show 0 ≤ sint.Z (cid % nc) ∧ sint.Z (cid % nc) < sint.Z ctr.len
        from ⟨by rw [hms]; word, by rw [hms, hcn]; exact hm⟩)]
      have hlen : ls.length = uint.nat nc := by rw [Hi.1]; word
      list_elem ls (sint.nat (cid % nc)) as l
      wp_apply wp_load_slice_index ctr (sint.Z (cid % nc)) ls DFrac.discard l (by word) $$ [$Hc] with -
      · ipureintro; exact Hl_lookup
      ihave #Hinv := BigSepL.bigSepL_lookup (Φ := fun _ l => iprop(inv genN (∃ v, sync.atomic.ownUint64 l (DFrac.own 1) v))) Hl_lookup $$ Hls
      ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
      · iPkgInit
      wp_apply _root_.Perennial.sync.atomic.Uint64.wp_Add _ (W64 1) $$ [$Hat]
      iinv Hinv with ⟨%v, >Hv⟩ Hclose
      iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑genN from Std.LawfulSet.empty_subset)
      iintro Hmask
      inext
      iexists v
      iframe Hv
      iintro Hv
      imod Hmask with -
      imod Hclose $$ [Hv] with -
      · inext; iexists v + W64 1; iexact Hv
      imodintro
      wp_auto
      wp_apply wp_opID as %sl ⟨Hsl, -⟩
      wp_apply wp_bytes_to_string $$ [Hsl] as -
      · iexact Hsl
      iapply HΦ
      imodintro
      ipureintro
      exact ⟨⟨_, genPut_ok _ (opIDB_length _ _)⟩, rfl⟩
    · iapply HΦ
      imodintro
      ipureintro
      exact ⟨⟨_, genGet_ok r⟩, rfl⟩

end proof

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
