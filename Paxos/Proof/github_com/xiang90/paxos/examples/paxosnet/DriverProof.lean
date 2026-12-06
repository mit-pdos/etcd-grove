/- Lean-first (no Rocq counterpart).

The proofs of paxos's driver (`examples/paxosnet/paxosnet.go`): the codec, the generator and its
digits, `attempt`, `serveAddrs`, and the entry points over the deployment (`Orch`, `Client`/`runClient`,
`Acceptor`, `Learner`, and their returns at once on a malformed deployment), from their callees' specs
(remote's, the paxos package's, the deployment's), taken as hypotheses. (Until 2026-12-01 the kit's
`KitProof.lean`, notes/dsv-paxos.md; `Codec.wp_proof` and the masks are its, unchanged.)
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.ModelSet
public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.Specs
public import Paxos.Spec.github_com.xiang90.paxos.examples.paxosnet.WellFormed
public import Paxos.Spec.github_com.xiang90.paxos.examples.paxosnet.PaxosAddrs
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Check
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient
public import Perennial.Spec.time.Sleep
public import Proof.math.rand.IntnPos
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

namespace github_com.xiang90.paxos.examples.paxosnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

attribute [local instance] GooseGlobalGS.gooseInvGS

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.xiang90.paxos.examples.paxosnet.Assumptions]

local notation "kpkg" => pkg_id.github_com.xiang90.paxos.examples.paxosnet

set_option goose.wp.extras true

theorem attempt.wp_proof : attempt.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  iapply HΦ
  itrivial

theorem digit.wp_proof : digit.spec (GF := GF) (hG := hG) := by
  intro n
  wp_start as -
  wp_auto
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.SliceType go.byte))))
    (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := w8) (t := go.byte) [W8 (uint.Z (W64 48 + n % W64 10))]
  wp_auto
  isplitl []
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_apply wp_bytes_to_string $$ [Hsl] as -
  · iexact Hsl
  iapply HΦ
  ipureintro
  rfl

theorem digits_aux (wp_digit : digit.spec (GF := GF) (hG := hG)) (k : Nat) :
    ∀ n : w64, uint.nat n < 10 ^ (k + 1) →
    {{ (True : IProp GF) }}
      (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.digits)) (Val #n))
    {{ (s : GoString), RET #s; ⌜s.length ≤ k + 1⌝ }} := by
  induction k with
  | zero =>
    intro n hn
    wp_start as -
    wp_auto
    wp_if_destruct
    · wp_apply wp_digit as %s %Hs
      iapply HΦ
      ipureintro
      omega
    · exfalso; simp at hn; word
  | succ k ih =>
    intro n hn
    wp_start as -
    wp_auto
    wp_if_destruct
    · wp_apply wp_digit as %s %Hs
      iapply HΦ
      ipureintro
      omega
    · wp_apply ih (n / W64 10) (by rw [Nat.pow_succ] at hn; word) as %s1 %Hs1
      wp_apply wp_digit as %s2 %Hs2
      iapply HΦ
      ipureintro
      simp only [List.length_append]
      omega

theorem digits.wp_proof (wp_digit : digit.spec (GF := GF) (hG := hG)) :
    digits.spec (GF := GF) (hG := hG) := by
  intro n
  iintro %Φ - HΦ
  iapply digits_aux wp_digit 19 n (by word) $$ []
  · itrivial
  iintro !> %s %Hs
  iapply HΦ
  ipureintro
  exact Hs

theorem serveAddrs.wp_proof : serveAddrs.spec (GF := GF) (hG := hG) := by
  intro v D
  wp_start as #Hd
  wp_auto
  iunfold paxos_dist.deployRepr at Hd
  icases Hd with ⟨#Ha, #Hl, #Hc⟩
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hlc
  ihave HI : (∃ (k : Nat) (mv : github_com.xiang90.paxos.examples.paxosnet.ClientAddrs) (asl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ mv ∗ "Hasp" ∷ as_ptr ↦ asl ∗
      "Has" ∷ asl ↦* (D.clients.take k).map paxos_dist.ClientAddrs.serve ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.clients.length⌝ : IProp GF)
    $$ [i c «as»]
  · iexists 0, _, slice.nil
    iframe
    isplitl []
    · simp only [List.take_zero, List.map_nil]
      iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < D.clients.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Clients'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.clients[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (k : Int)))
      (D.clients.map paxos_dist.ClientAddrs.val) DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    wp_apply wp_slice_literal (V := GoString) [mm.serve]
    isplitr
    · ipureintro; rfl
    iintro %csl ⟨Hcsl, -⟩
    wp_apply (wp_slice_append asl _ _ [mm.serve] (DFrac.own 1)) $$ [Has Hcap Hcsl] as %asl2 ⟨Has, Hcap, -⟩
    · iframe
    have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
    wp_for_post
    iframe
    iexists (k + 1), _, asl2
    rw [hwk, List.take_add_one, hmm, Option.toList_some, List.map_append]
    iframe
    ipureintro
    exact hk
  · have hkl : k = D.clients.length := by word
    subst hkl
    rw [List.take_length]
    try wp_auto
    iapply HΦ
    unfold paxos_dist.Deployment.serveAddrs
    iframe

section ns
variable [π : NetProtoGS] [ρ : RemoteGS]
variable [github_com.xiang90.paxos.PaxosNs]

theorem Codec.wp_proof : Codec.spec (GF := GF) (hG := hG) := by
  intro Γ
  wp_start
  wp_auto
  wp_func_lits
  wp_auto
  iapply HΦ
  iapply codecOk_ofValues
  unfold codecOkV woR.vals
  simp only
  isplitr
  · -- EncIn
    iintro %i
    iintro !> %Φ' - HΦ'
    wp_auto
    wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
    iapply HΦ'
    iexact Hsl
  isplitr
  · -- DecIn
    iintro %i %b %dq
    iintro !> %Φ' Hb HΦ'
    wp_auto
    wp_apply wp_bytes_to_string $$ [Hb] as Hb
    · iexact Hb
    iapply HΦ'
    ipureintro
    intro _
    rfl
  isplitr
  · -- EncOut
    iintro %v %Hv
    obtain ⟨u, w, rfl⟩ : ∃ (u : Bool) (w : BStr), v = outV u w.1 := by
      rcases Hv with ⟨o, h⟩ | ⟨_, h⟩
      · exact ⟨_, _, h⟩
      · exact ⟨_, ⟨[], by simp⟩, h⟩
    iintro !> %Φ' - HΦ'
    rw [encOutV_outV]
    have hw := w.2
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
    wp_apply (wp_slice_make3 (V := w8) (W64 1) (W64 1 + W64 w.1.length) (by word))
      as %b ⟨Hb, Hcap, -⟩
    ihave %Hbl := ownSlice_len _ _ _ $$ Hb
    have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z b.len := by
      obtain ⟨h1, h2⟩ := Hbl; simp only [List.length_replicate] at h1; word
    cases u
    · wp_auto
      wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
      wp_apply wp_slice_append (V := w8) $$ [$Hb $Hcap $Hsl] as %b' ⟨Hb', -, -⟩
      iapply HΦ'
      simp only [encOutB, Bool.false_eq_true, ↓reduceIte]
      rw [show List.replicate 1 (zero_val w8) ++ w.val = W8 0 :: w.val from rfl]
      iexact Hb'
    · wp_auto
      rw [ite_eq_left h0]
      wp_apply wp_store_slice_index b (sint.Z (W64 0)) _ (W8 1) $$ [Hb] as Hb
      · iframe Hb; ipureintro; simp
      wp_auto
      wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
      wp_apply wp_slice_append (V := w8) $$ [$Hb $Hcap $Hsl] as %b' ⟨Hb', -, -⟩
      iapply HΦ'
      simp only [encOutB, ↓reduceIte]
      rw [show (List.replicate 1 (zero_val w8)).set 0 (W8 1) ++ w.val = W8 1 :: w.val from rfl]
      iexact Hb'
  isplitr
  · -- DecOut
    iintro %v %b %dq %Hv
    obtain ⟨u, w, rfl⟩ : ∃ (u : Bool) (w : BStr), v = outV u w.1 := by
      rcases Hv with ⟨o, h⟩ | ⟨_, h⟩
      · exact ⟨_, _, h⟩
      · exact ⟨_, ⟨[], by simp⟩, h⟩
    iintro !> %Φ' Hb HΦ'
    rw [encOutV_outV]
    simp only [encOutB]
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
    have hw := w.2
    have hb1 : 1 ≤ sint.Z b.len := by
      obtain ⟨h1, h2⟩ := Hlen; simp only [List.length_cons] at h1
      have h3 : ((sint.nat b.len : Nat) : Int) = sint.Z b.len := Int.toNat_of_nonneg h2
      omega
    have h0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z b.len := by
      constructor <;> word
    wp_auto
    wp_if_destruct
    · exfalso; word
    rw [ite_eq_left h0]
    wp_apply wp_load_slice_index b (sint.Z (W64 0)) _ dq (if u then W8 1 else W8 0) (by word)
      $$ [Hb] as Hb
    · iframe Hb; ipureintro; rfl
    wp_if_destruct
    · exfalso; cases u <;> simp only [Bool.false_eq_true, ↓reduceIte] at Hif <;> word
    rw [ite_eq_left h0]
    wp_apply wp_load_slice_index b (sint.Z (W64 0)) _ dq (if u then W8 1 else W8 0) (by word)
      $$ [Hb] as Hb
    · iframe Hb; ipureintro; rfl
    wp_auto
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z b.len ∧
      sint.Z b.len ≤ sint.Z b.cap from ⟨by word, by word, Hwf.2⟩)]
    icases (ownSlice_split_all (W64 1) b dq _ ⟨by word, by word⟩).1 $$ Hb with ⟨Hb1, Hb2⟩
    rw [show sint.nat (W64 1) = 1 from rfl, List.drop_one, List.tail_cons]
    wp_apply wp_bytes_to_string $$ [Hb2] as Hb2
    · iexact Hb2
    iapply HΦ'
    ipureintro
    intro _
    cases u <;> rfl
  isplitr
  · -- IsRead
    iintro %i
    iintro !> %Φ' - HΦ'
    wp_auto
    rw [show (!woB.isWrite i) = false from rfl]
    iapply HΦ'
    itrivial
  isplitr
  · -- Unknown
    iintro %i
    iintro !> %Φ' - HΦ'
    wp_auto
    iapply HΦ'
    itrivial
  isplitr
  · -- IsUnknown, an output
    iintro %o
    iintro !> %Φ' - HΦ'
    wp_auto
    iapply HΦ'
    itrivial
  · -- IsUnknown, an unknown output
    iintro %i
    iintro !> %Φ' - HΦ'
    wp_auto
    iapply HΦ'
    itrivial

/-! ## Masks, injectivity, the model's decoder -/

theorem pendN_paxos : (↑pendN : CoPset) ⊆ ⊤ \ paxosEop := by
  intro p hp
  have h1 := nclose_subseteq (nroot.@"remote") "pend" p hp
  rw [LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, ?_⟩
  unfold paxosEop paxosN slotsN
  rw [LawfulSet.mem_union]
  rintro (h | h)
  · exact ndot_ne_disjoint nroot (show "remote" ≠ "paxos" by decide) p ⟨h1, h⟩
  · exact ndot_ne_disjoint nroot (show "remote" ≠ "paxos_slot" by decide) p ⟨h1, h⟩

theorem lintestN_paxos :
    (↑EtcdGrove.lintest.lintestN : CoPset) ⊆ ⊤ \ (paxosEop ∪ ↑pendN) := by
  intro p hp
  change p ∈ (↑(nroot.@"lintest") : CoPset) at hp
  rw [LawfulSet.mem_diff, LawfulSet.mem_union, not_or]
  refine ⟨CoPset.mem_full, ?_, ?_⟩
  · unfold paxosEop paxosN slotsN
    rw [LawfulSet.mem_union]
    rintro (h | h)
    · exact ndot_ne_disjoint nroot (show "lintest" ≠ "paxos" by decide) p ⟨hp, h⟩
    · exact ndot_ne_disjoint nroot (show "lintest" ≠ "paxos_slot" by decide) p ⟨hp, h⟩
  · intro h
    have h1 := nclose_subseteq (nroot.@"remote") "pend" p h
    exact ndot_ne_disjoint nroot (show "lintest" ≠ "remote" by decide) p ⟨hp, h1⟩

/-- Distinct outputs have distinct bytes. -/
theorem woR_encOut_inj (Γ : Names) (o o' : BStr)
    (h : (woR (Gg := hG.goose_globalGS) Γ).encOut o = (woR (Gg := hG.goose_globalGS) Γ).encOut o') :
    o = o' := by
  simp only [woR, woR.vals, RVals.toR, RWire.ofValues, encOutV_outV, encOutB] at h
  exact Subtype.ext (List.cons.inj h).2

/-- The empty string, bounded. -/
def bEmpty : BStr := ⟨[], by simp⟩

/-- **porcupine's model is the pending-writes model** of the far side's store `woR Γ`. -/
theorem woS_pendDec (Γ : Names) : PendDecV (woR.vals (Gg := hG.goose_globalGS) Γ) (woS (GF := GF)) :=
  .ofTotal (fun _ => rfl) {
  init := rfl
  ok s i o := linkv.pM_step woB woDec s _ i _ (woDec_box i false o)
  err s i := linkv.pM_step woB woDec s _ i _ (woDec_box i true bEmpty)
  ioOk_ok i o := BI.pure_intro ⟨⟨i, rfl⟩, false, o, rfl⟩
  ioOk_err i := BI.pure_intro ⟨⟨i, rfl⟩, true, bEmpty, rfl⟩
  noObs _ := rfl }

theorem Gen.wp_proof (wp_digits : digits.spec (GF := GF) (hG := hG)) :
    Gen.spec (GF := GF) (hG := hG) := by
  unfold Gen.spec EtcdGrove.lintest.genSpec
  iintro %id
  wp_start as _
  wp_auto
  wp_apply wp_digits as %s %Hs
  iapply HΦ
  imodintro
  ipureintro
  exact ⟨⟨go!"v" ++ s, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩, rfl⟩

theorem pendCtx_woS (Γ : Names) (γp : PendNames) :
    pendCtx (Gg := hG.goose_globalGS) (woR Γ) (woS0 (GF := GF)) γp =
      pendCtx (Gg := hG.goose_globalGS) (woR Γ) (woS (GF := GF)) γp := rfl

theorem pendLib_woS (γp : PendNames) :
    pendLib (Gg := hG.goose_globalGS) (woS0 (GF := GF)) γp (woS0 (GF := GF)).M.init =
      pendLib (Gg := hG.goose_globalGS) (woS (GF := GF)) γp (woS (GF := GF)).M.init := rfl

end ns

/-! ## The entry points on the well-formed deployment -/

section good
variable [π : NetProtoGS] [ρ : RemoteGS]
variable [PxCfg]

open PxCfg

/-- The slices' lengths of the deployment's Go value, as the code passes them to paxos. -/
theorem lens_eq (v : github_com.xiang90.paxos.examples.paxosnet.Deployment)
    (h : cfgD.na = sint.nat v.Acceptors'.len ∧ 0 ≤ sint.Z v.Acceptors'.len ∧
      cfgD.nl = sint.nat v.Learners'.len ∧ 0 ≤ sint.Z v.Learners'.len ∧
      cfgD.nc = sint.nat v.Clients'.len ∧ 0 ≤ sint.Z v.Clients'.len) :
    v.Acceptors'.len = W64 (github_com.xiang90.paxos.nA : Int) ∧
      v.Learners'.len = W64 (github_com.xiang90.paxos.nL : Int) ∧
      v.Clients'.len = W64 (github_com.xiang90.paxos.nC : Int) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [nA_eq, nL_eq, nC_eq, h1, h3, h5]
  refine ⟨?_, ?_, ?_⟩ <;> word

theorem Orch.wp_proof
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_Model : Model.spec (GF := GF) (hG := hG))
    (wp_serveAddrs : serveAddrs.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_Gen : Gen.spec (GF := GF) (hG := hG))
    (wp_attempt : attempt.spec (GF := GF) (hG := hG))
    (wp_Check : github_com.mit_pdos.etcd_grove.examples.lib.remote.Check.spec (GF := GF) (hG := hG)
      (St := Option GoString) (I := BStr) (O := BStr)) :
    Orch.spec (GF := GF) (hG := hG) := by
  intro Γ γp v hrb
  rw [pendCtx_woS, pendLib_woS]
  wp_start as ⟨#Hrepr, #Hra, #Hmap, #Hpend, Hlib, Hbud⟩
  ihave #Hcc : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  have hnC := github_com.xiang90.paxos.nC_bounds
  wp_auto
  wp_apply wp_WellFormed v cfgD $$ [Hrepr]
  · iframe #
  rw [decide_eq_true cfgWF]
  wp_auto
  wp_apply wp_Model as %m #Hm
  wp_apply wp_serveAddrs v cfgD $$ [Hrepr] as %addrs Haddrs
  · iframe #
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Haddrs with #Haddrs
  imodintro
  wp_apply (wp_Codec Γ) as %cd #Hcd
  ihave #Hrand : isPkgInit (PROP := IProp GF) pkg_id.math.rand $$ []
  · iPkgInit
  wp_apply math.rand.wp_Intn_pos (W64 1) (by decide) as %x %Hx
  have hx : x = W64 0 := by word
  subst hx
  rw [show (W64 1 + W64 0 : w64) = W64 1 from rfl]
  wp_apply wp_attempt as %d -
  ihave %Hal := ownSlice_len _ _ _ $$ Haddrs
  have hlen' : sint.Z addrs.len = (github_com.xiang90.paxos.nC : Int) := by
    have := Hal.1; rw [serveAddrs_length] at this; word
  ihave #Hm' := EtcdGrove.lintest.isModel_const woS m $$ Hm
  wp_apply wp_Check (woR Γ) (EtcdGrove.lintest.LinFam.const woS) (woR.vals Γ).dec γp m addrs
    cfgD.serveAddrs cd _ (W64 1) d pendN_paxos
    lintestN_paxos (PendDecV.toF (woS_pendDec Γ)) (woR_encOut_inj Γ) (fun st => woR_timeless Γ st) hrb
    (by rw [hlen']; omega) (by decide) (by rw [hlen']; simp; omega) 3 (by decide) $$ [Hlib Hbud]
  · iframe #
    iframe Hlib Hbud
    iapply (show ⊢ EtcdGrove.lintest.genSpec (GF := GF)
        (functions github_com.xiang90.paxos.examples.paxosnet.Gen [])
        (fun x => iprop(∃ i, ⌜x = (woR.vals (Gg := hG.goose_globalGS) Γ).iv i⌝)) from wp_Gen)
  iapply HΦ
  itrivial

theorem runClient.wp_proof
    (wp_PaxosAddrs : PaxosAddrs.spec (GF := GF) (hG := hG))
    (wp_NewNetCluster : github_com.xiang90.paxos.NewNetCluster.spec (GF := GF) (hG := hG))
    (wp_Propose : github_com.xiang90.paxos.NetCluster.Propose.spec (GF := GF) (hG := hG))
    (wp_Codec : Codec.spec (GF := GF) (hG := hG))
    (wp_attempt : attempt.spec (GF := GF) (hG := hG))
    (wp_ServeClient : github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient.spec
      (GF := GF) (hG := hG) (I := BStr) (O := BStr)) :
    runClient.spec (GF := GF) (hG := hG) := by
  intro Γ c v hc
  wp_start as ⟨#Hrepr, #Hpx, #Hprotos, Htok, #Hra, #Hmap⟩
  ihave #Hpp : isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.paxos $$ []
  · iPkgInit
  ihave #Hrp : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave #Hrand : isPkgInit (PROP := IProp GF) pkg_id.math.rand $$ []
  · iPkgInit
  ihave %Hlens := paxos_dist.deployRepr_lens v cfgD $$ Hrepr
  obtain ⟨hA, hL, hC⟩ := lens_eq v Hlens
  have hnC := github_com.xiang90.paxos.nC_bounds
  wp_auto
  wp_apply wp_PaxosAddrs v cfgD $$ [Hrepr] as %sl ⟨Hsl, -⟩
  · iframe #
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imodintro
  rw [hA, hL, hC]
  have hc' : uint.nat (W64 (c : Int)) < github_com.xiang90.paxos.nC := by word
  wp_apply wp_NewNetCluster Γ sl pxAddrs (W64 c) pxAddrs_length hc' $$ [Htok] as %cl #Hcl
  · iframe Hpx Hsl Hprotos Htok
  irename cl => Hclp
  irename c => Hcp
  ipersist Hclp
  ipersist Hcp
  ihave #Hrepr' := Hrepr
  iunfold paxos_dist.deployRepr at Hrepr'
  icases Hrepr' with ⟨-, -, #Hcs⟩
  have hck : c < cfgD.clients.length := hc
  obtain ⟨mm, hmm⟩ : ∃ mm, cfgD.clients[c]? = some mm := ⟨_, List.getElem?_eq_getElem hck⟩
  have hserve : mm.serve = serveAddr c := by
    simp [serveAddr, paxos_dist.Deployment.serveAddrs, List.getD_eq_getElem?_getD, hmm]
  have h0 : 0 ≤ sint.Z (W64 (c : Int)) := by word
  have hcl : sint.Z (W64 (c : Int)) < sint.Z v.Clients'.len := by rw [hC]; word
  have hlk : (cfgD.clients.map paxos_dist.ClientAddrs.val)[(sint.Z (W64 (c : Int))).toNat]? =
      some mm.val := by
    rw [show (sint.Z (W64 (c : Int))).toNat = c by word, List.getElem?_map, hmm]; rfl
  icases ownSlice_elem_acc (sint.Z (W64 (c : Int))) _ v.Clients' DFrac.discard _ h0 hlk $$ Hcs
    with ⟨#Hel, -⟩
  iStructNamed Hel
  simp only [h0, hcl, and_self, ↓reduceIte]
  wp_auto
  wp_apply (wp_Codec Γ) as %cd #Hcd
  wp_apply wp_attempt as %d -
  ihave #Hra' : remoteAddr (Gg := hG.goose_globalGS) (woR Γ) mm.serve $$ []
  · rw [hserve]; iexact Hra
  iclear Hra
  wp_apply wp_ServeClient (RBase.svc (Gg := hG.goose_globalGS) (woR Γ)) _ _ _ _ cd d
    (fun sys => iprop(⌜sys = interface.mkOk (go.GoType.PointerType
      github_com.xiang90.paxos.NetCluster.ty) #cl⌝)) $$ [] as ⟨⟩
  iframe #
  isplit
  · iapply codecOk_wireOk $$ Hcd
  isplit
  · -- the operation: client `c`'s proposal
    iapply opMaybe_svcOp
    iapply opMaybe_ofValues
    unfold opMaybeV
    iintro %sys %i %Φo
    iintro !> %Φr ⟨%Hsys, HL, -⟩ HΦr
    subst Hsys
    rw [slotUpd_write _ rfl]
    ihave HAU := lin_opAU Γ i Φo $$ HL
    wp_auto
    wp_apply math.rand.wp_Intn_pos (W64 1000 + W64 1) (by decide) as %w0 -
    wp_apply time.wp_Sleep
    have hi := i.2
    ihave Hwp := wp_Propose Γ pxAddrs cl (W64 c) (W64 10000) i.1 (fun w => Φo (bnd w i)) hc' hi
      $$ Hpp Hcl HAU
    simp only [github_com.xiang90.paxos.examples.paxosnet.ProposeWaitMs]
    wp_bind (App (App (App (Val (cl @!! go.GoType.PointerType github_com.xiang90.paxos.NetCluster.ty @!! go!"Propose"))
          (Val #(W64 c))) (Val #i.1)) (Val #(W64 10000)))
    iapply wp_wand $$ Hwp
    iintro %r Hr
    icases Hr with (⟨%w, ⟨%Hr, %Hw⟩, HQ⟩ | %Hr)
    · subst Hr
      wp_auto
      iapply HΦr
      isplitr
      · ipureintro; first | rfl | trivial
      ileft
      iexists bnd w i
      rw [bnd_of Hw i]
      iframe HQ
      ipureintro; rfl
    · obtain ⟨x, rfl⟩ := Hr
      wp_auto
      iapply HΦr
      isplitr
      · ipureintro; first | rfl | trivial
      iright
      ipureintro; rfl
  · -- the client's system: its node
    iintro %Φr HΦr
    wp_auto
    iapply HΦr
    ipureintro; rfl

theorem Client.wp_proof
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_runClient : runClient.spec (GF := GF) (hG := hG)) :
    Client.spec (GF := GF) (hG := hG) := by
  intro Γ c v hc
  wp_start as ⟨#Hrepr, #Hpx, #Hprotos, Htok, #Hra, #Hmap⟩
  ihave %Hlens := paxos_dist.deployRepr_lens v cfgD $$ Hrepr
  obtain ⟨hA, hL, hC⟩ := lens_eq v Hlens
  have hnC := github_com.xiang90.paxos.nC_bounds
  wp_auto
  wp_apply wp_WellFormed v cfgD $$ [Hrepr]
  · iframe #
  rw [decide_eq_true cfgWF]
  wp_auto
  rw [hC]
  wp_if_destruct
  · exfalso; word
  wp_apply wp_runClient Γ c v hc $$ [Htok] as %hf
  · iframe # ∗
  exact hf.elim

theorem Acceptor.wp_proof
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_PaxosAddrs : PaxosAddrs.spec (GF := GF) (hG := hG))
    (wp_RunServer : github_com.xiang90.paxos.RunServer.spec (GF := GF) (hG := hG)) :
    Acceptor.spec (GF := GF) (hG := hG) := by
  intro Γ i v hi
  wp_start as ⟨#Hrepr, #Hpx, #Hprotos, Hst⟩
  ihave #Hpp : isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.paxos $$ []
  · iPkgInit
  ihave %Hlens := paxos_dist.deployRepr_lens v cfgD $$ Hrepr
  obtain ⟨hA, hL, hC⟩ := lens_eq v Hlens
  have hnA := github_com.xiang90.paxos.nA_bounds
  have hnL := github_com.xiang90.paxos.nL_bound
  have hnC := github_com.xiang90.paxos.nC_bounds
  wp_auto
  wp_apply wp_WellFormed v cfgD $$ [Hrepr]
  · iframe #
  rw [decide_eq_true cfgWF]
  wp_auto
  rw [hA]
  wp_if_destruct
  · exfalso; word
  wp_apply wp_PaxosAddrs v cfgD $$ [Hrepr] as %sl ⟨Hsl, -⟩
  · iframe #
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imodintro
  rw [hA, hL, hC]
  have hme : 1 ≤ uint.nat (W64 1 + W64 (i : Int)) ∧
      uint.nat (W64 1 + W64 (i : Int)) ≤ github_com.xiang90.paxos.nA + github_com.xiang90.paxos.nL := by
    constructor <;> word
  wp_apply wp_RunServer Γ sl pxAddrs (W64 1 + W64 i) pxAddrs_length hme $$ [Hst] as %hf
  · iframe Hpx Hsl Hprotos
    rw [if_pos (by word), show (W64 1 + W64 (i : Int) : w64) = W64 ((i + 1 : Nat) : Int) by word]
    iexact Hst
  exact hf.elim

theorem Learner.wp_proof
    (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG))
    (wp_PaxosAddrs : PaxosAddrs.spec (GF := GF) (hG := hG))
    (wp_RunServer : github_com.xiang90.paxos.RunServer.spec (GF := GF) (hG := hG)) :
    Learner.spec (GF := GF) (hG := hG) := by
  intro Γ j v hj
  wp_start as ⟨#Hrepr, #Hpx, #Hprotos⟩
  ihave #Hpp : isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.paxos $$ []
  · iPkgInit
  ihave %Hlens := paxos_dist.deployRepr_lens v cfgD $$ Hrepr
  obtain ⟨hA, hL, hC⟩ := lens_eq v Hlens
  have hnA := github_com.xiang90.paxos.nA_bounds
  have hnL := github_com.xiang90.paxos.nL_bound
  have hnC := github_com.xiang90.paxos.nC_bounds
  wp_auto
  wp_apply wp_WellFormed v cfgD $$ [Hrepr]
  · iframe #
  rw [decide_eq_true cfgWF]
  wp_auto
  rw [hL]
  wp_if_destruct
  · exfalso; word
  wp_apply wp_PaxosAddrs v cfgD $$ [Hrepr] as %sl ⟨Hsl, -⟩
  · iframe #
  iapply fupd_wp
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imodintro
  rw [hA, hL, hC]
  have hme : 1 ≤ uint.nat (W64 (github_com.xiang90.paxos.nA : Int) + W64 1 + W64 (j : Int)) ∧
      uint.nat (W64 (github_com.xiang90.paxos.nA : Int) + W64 1 + W64 (j : Int)) ≤
        github_com.xiang90.paxos.nA + github_com.xiang90.paxos.nL := by
    constructor <;> word
  wp_apply wp_RunServer Γ sl pxAddrs (W64 (github_com.xiang90.paxos.nA : Int) + W64 1 + W64 j)
    pxAddrs_length hme $$ [] as %hf
  · iframe Hpx Hsl Hprotos
    rw [if_neg (by word)]
    itrivial
  exact hf.elim

end good

/-! ## The entry points on a malformed deployment, or an index that is no machine's -/

theorem Orch.wp_proofBad (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG)) :
    Orch.specBad (GF := GF) (hG := hG) := by
  intro v D hD
  wp_start as #Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  rw [decide_eq_false hD]
  wp_auto
  iapply HΦ
  itrivial

theorem Client.wp_proofBad (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG)) :
    Client.specBad (GF := GF) (hG := hG) := by
  intro v D c hbad
  wp_start as #Hrepr
  ihave %Hlen := paxos_dist.deployRepr_lens v D $$ Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  by_cases hD : D.WF
  · have hc : D.nc ≤ uint.nat c := hbad.resolve_left (fun h => h hD)
    rw [decide_eq_true hD]
    wp_auto
    repeat' wp_if_destruct
    all_goals first
      | (iapply HΦ; itrivial)
      | (exfalso; word)
  · rw [decide_eq_false hD]
    wp_auto
    iapply HΦ
    itrivial

theorem Acceptor.wp_proofBad (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG)) :
    Acceptor.specBad (GF := GF) (hG := hG) := by
  intro v D i hbad
  wp_start as #Hrepr
  ihave %Hlen := paxos_dist.deployRepr_lens v D $$ Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  by_cases hD : D.WF
  · have hi : D.na ≤ uint.nat i := hbad.resolve_left (fun h => h hD)
    rw [decide_eq_true hD]
    wp_auto
    repeat' wp_if_destruct
    all_goals first
      | (iapply HΦ; itrivial)
      | (exfalso; word)
  · rw [decide_eq_false hD]
    wp_auto
    iapply HΦ
    itrivial

theorem Learner.wp_proofBad (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG)) :
    Learner.specBad (GF := GF) (hG := hG) := by
  intro v D j hbad
  wp_start as #Hrepr
  ihave %Hlen := paxos_dist.deployRepr_lens v D $$ Hrepr
  wp_auto
  wp_apply wp_WellFormed v D $$ [Hrepr]
  · iframe #
  by_cases hD : D.WF
  · have hj : D.nl ≤ uint.nat j := hbad.resolve_left (fun h => h hD)
    rw [decide_eq_true hD]
    wp_auto
    repeat' wp_if_destruct
    all_goals first
      | (iapply HΦ; itrivial)
      | (exfalso; word)
  · rw [decide_eq_false hD]
    wp_auto
    iapply HΦ
    itrivial

end proof

end github_com.xiang90.paxos.examples.paxosnet
end Perennial
