/-
Lean-first (no Rocq counterpart).

The proof of `checkRound`: the round's start (the clock moved to round `ρ + 1`, the round's names and
history invariant allocated, the history's lock over `histR`); the earlier rounds' pending
transactions recorded again (`tok_reissue`, `history.add`); the clients forked through the wait
group as a thread-token join at level `0` (`sync.tokJoinL`, as `etcd/dist/client`'s `CallAll`), each
with a fraction of the history's handle, all of it back at `wg.Wait`; the round's commits sealed
(`hist_seal`) and the durable log read then (`read_es0`); the audit; the history closed
(`hist_close`); porcupine's check, which accepts (`round_facts`, the witness's law, through the
history's decoder: `opsIoOk_of`, `linearizable_viaDec`); and the next round's start, its pending
transactions the round's unknown writable committing ones (`next_closed`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.checkRound
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.history__add
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.client
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.audit
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.modelFrom
public import Spec.github_com.anishathalye.porcupine.CheckOperations
public import Perennial.Spec.math.rand.Intn
public import Perennial.Proof.sync.WaitGroupTokJoinL
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.RoundClose
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas
public import Net.Proof.net.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open github_com.anishathalye.porcupine
open bbolt (Data BktData BoltEnt bktEnts)
open Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- The wait group's namespace. -/
def checkRoundN : Namespace := nroot.@"etcdapi.checkRound"

theorem checkRound.wp_proof (wp_add : history.add.spec (GF := GF) (hG := hG))
    (wp_client : client.spec (GF := GF) (hG := hG))
    (wp_audit : audit.spec (GF := GF) (hG := hG))
    (wp_modelFrom : modelFrom.spec (GF := GF) (hG := hG))
    (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG))
    (wp_Add : sync.WaitGroup.Add.spec (GF := GF) (hG := hG))
    (wp_Done : sync.WaitGroup.Done.spec (GF := GF) (hG := hG))
    (wp_Wait : sync.WaitGroup.Wait.spec (GF := GF) (hG := hG))
    (wp_CheckOperations : porcupine.CheckOperations.spec (GF := GF) (hG := hG))
    (Hlaw : roundWitness.law) :
    checkRound.spec (GF := GF) (hG := hG) := by
  intro Htb Hrbi d ρ r
  have Hrb := Hrbi.receiptBound_le
  wp_start as ⟨#Ha, #Hlog, #Hclk, Hri, Htok⟩
  ihave #Prand : isPkgInit (PROP := IProp GF) pkg_id.math.rand $$ []
  · iPkgInit
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  unfold roundInv
  icases Hri with ⟨%es_a, %ps, %rounds, %c, #Hst, #Hda, %Hold, Hpend, Hrounds, %Hlen, Hcl, Hcur⟩
  wp_auto_lc 2
  -- the round's start: the clock at `(ρ + 1, 0)`, the round's names, the history's invariant and lock
  iapply fupd_wp
  imod clk_round ⊤ (fun _ _ => CoPset.mem_full) ρ c $$ [$Hlc1 $Hclk $Hcur] with ⟨Hcur, #Hlb0⟩
  imod (round_alloc (GF := GF)) with ⟨%γr, HIss, HUn, Hw, Hcw, Habs1, Habs2, Hl1, Hl2, Hs1, Hs2⟩
  imod monoListAuthOwn_update_app (γ := eg.rounds) (l := rounds) [γr] $$ Hrounds with ⟨Hrounds, #Hrlb⟩
  ihave #Hround : roundIs (GF := GF) (ρ + 1) γr $$ []
  · unfold roundIs
    iapply monoListIdxOwn_get (ρ + 1) γr (by rw [List.getElem?_append_right (by omega)]; simp [Hlen]) $$ Hrlb
  iStructNamedSuffix «$r0» "0"
  iclear _0
  rw [show (zero_val history).clock' = W64 ((0 : Nat) : Int) from rfl,
    show (zero_val history).ops' = (slice.nil : GoSlice) from rfl]
  icases (typedPointsto_half_split (hClock «$r0_ptr») _ 1).1 $$ clock0 with ⟨Hc1, Hc2⟩
  icases (typedPointsto_half_split (hOps «$r0_ptr») _ 1).1 $$ ops0 with ⟨Ho1, Ho2⟩
  ihave #Hnil := ownSlice_nil (V := Operation) (GF := GF) DFrac.discard
  imod inv_alloc histN ⊤ (histInv (GF := GF) (ρ + 1) «$r0_ptr» γr) $$ [Hc2 Ho2 Hcur Habs2 HIss HUn Hl2 Hs2]
    with #Hinv
  · inext
    unfold histInv
    ileft
    unfold histOpen
    iexists 0, slice.nil, [], [], ∅, ∅
    isplitr
    · ipureintro; decide
    isplitr
    · ipureintro; intro r hr; cases hr
    isplitr
    · ipureintro; exact receiptBound_pos
    isplitl [Hc2 Ho2 Hl2]
    · unfold histFields
      ileft
      isplitl [Hc2]
      · iexact Hc2
      iframe
    isplitr
    · iexact Hnil
    iframe Hcur Habs2 HIss HUn
    isplitr
    · iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
    isplitr
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
    isplitr
    · iapply (BigSepM.bigSepM_empty (PROP := IProp GF)).2; iempintro
    isplitr
    · ipureintro; intro tok htok; simp at htok
    unfold histSeal
    ileft; iexact Hs2
  imod (receipt_zero (GF := GF)) with Hr0
  ihave Hcap := ownSliceCap_nil (V := Operation) (GF := GF)
  imod sync.init_Mutex (histR (GF := GF) «$r0_ptr» γr) ⊤ _ $$ mu0 [Hc1 Ho1 Hr0 Hcap Habs1 Hl1] with #Hmu
  · inext
    unfold histR
    iexists 0, slice.nil, [], []
    isplitl [Hc1]
    · iexact Hc1
    isplitl [Ho1]
    · iexact Ho1
    isplitr
    · iexact Hnil
    iframe
    try iexact Hcap
  ihave #Hhist : isHist (GF := GF) «$r0_ptr» (ρ + 1) γr $$ []
  · unfold isHist
    iframe Hround Hmu Hinv Hclk
    ipureintro; omega
  imodintro
  -- the earlier rounds' pending transactions, recorded again
  unfold pendRep
  icases Hpend with ⟨%xs, #Hxs, Hps⟩
  ihave %Hxl := ownSlice_len _ _ _ $$ Hxs
  ihave %Hpl := BigSepL2.bigSepL2_length $$ Hps
  ihave HP : (∃ (k : w64) (tv : ETxn),
      "i" ∷ i_ptr ↦ k ∗ "txn" ∷ txn_ptr ↦ tv ∗ "Hw" ∷ ghostVar γr.w 1 () ∗
      "Hs1" ∷ ghostVar γr.cseal (1 : Qp).half (none : Option (List Rec)) ∗
      "Hps" ∷ ([∗list] x;p ∈ xs.drop (sint.nat k);ps.drop (sint.nat k),
        txnOwn DFrac.discard x p.2 ∗ ⌜p.2.writable = true ∧ p.2.commit = true⌝ ∗
        (askedCommit p.1 p.2 ∨ noCommit p.1) ∗ recTok p.1) ∗
      "Hiss" ∷ ([∗list] p ∈ ps.take (sint.nat k), ghostMapElem γr.iss p.1 DFrac.discard ()) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z r.pending'.len⌝ : IProp GF) $$ [i txn Hw Hs1 Hps]
  · iexists W64 0, _
    iframe
    isplitr
    · rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
    ipureintro; exact ⟨by decide, Hxl.2⟩
  wp_for HP
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z r.pending'.len := ⟨Hk.1, Hif⟩
    have hkx : sint.nat k < xs.length := by rw [Hxl.1]; word
    have hkp : sint.nat k < ps.length := by omega
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply (lc := 1) (wp_load_slice_index r.pending' (sint.Z k) xs DFrac.discard xs[sint.nat k] Hk.1) $$ [] as -
    · iframe #; ipureintro; exact List.getElem?_eq_getElem hkx
    rw [List.drop_eq_getElem_cons hkx, List.drop_eq_getElem_cons hkp]
    icases BigSepL2.bigSepL2_cons.1 $$ Hps with ⟨⟨#Hx, %Hwc, #Hdec, Htk⟩, Hps⟩
    iapply fupd_wp
    imod tok_reissue ⊤ (fun _ _ => CoPset.mem_full) (ρ + 1) «$r0_ptr» γr ps[sint.nat k].1
      $$ [$Hlc1 $Hinv $Hround $Hw $Hs1 $Htk] with ⟨Hw, Hs1, Htk, Hun, #Hel⟩
    imodintro
    wp_apply wp_add «$r0_ptr» (ρ + 1) (1 : Qp).half (1 : Qp).half xs[sint.nat k] _ (W64 0)
      (W64 9223372036854775807) ⟨ps[sint.nat k].1, ps[sint.nat k].2, 0, ⟨false, []⟩, neverN⟩
      $$ [Hw Htk Hun] as Hv
    · iframe Htk Hun
      isplitl [Hw]
      · unfold histView
        iexists γr
        iframe Hw Hhist
      isplitr
      · iexact Hx
      isplitr
      · unfold outOwn resultsOwn
        isplitr
        · ipureintro; rfl
        iexists []
        rw [show (zero_val Outcome).Results' = (slice.nil : GoSlice) from rfl]
        isplitr
        · iapply ownSlice_nil
        iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
      isplitr
      · ipureintro; exact ⟨rfl, sint_never⟩
      unfold recOk recOut
      isplitr
      · iright; ipureintro; exact ⟨rfl, rfl⟩
      isplitr
      · icases Hdec with (#Hasked | #Hnc)
        · ileft; iframe Hasked; ipureintro; exact Hwc
        · iright; iexact Hnc
      simp only [Bool.false_eq_true, ↓reduceIte]
      ipureintro; simp
    unfold histView
    icases Hv with ⟨%γ', #Hh', Hw⟩
    ihave %Hγ := isHist_agree «$r0_ptr» (ρ + 1) γr γ' $$ [Hhist Hh']
    · iframe Hhist Hh'
    subst Hγ
    rw [Qp.half_add_half]
    ihave Hiss' : ([∗list] p ∈ ps.take (sint.nat k + 1), ghostMapElem (GF := GF) γr.iss p.1 DFrac.discard ())
      $$ [Hiss]
    · rw [List.take_add_one, List.getElem?_eq_getElem hkp, Option.toList_some]
      iapply BigSepL.bigSepL_snoc.2
      iframe Hiss Hel
    wp_for_post
    iframe
    iexists k + W64 1, xs[sint.nat k]
    have hs := sint_nat_succ_of_lt k r.pending'.len Hk.1 Hif
    have hk' := sint_succ_le_of_lt k r.pending'.len Hk.1 Hif
    rw [hs]
    iframe
    ipureintro; exact hk'
  -- the clients, forked until a coin says stop
  iclear Hps
  imod sync.init_WaitGroup (checkRoundN.@"wg") wg_ptr $$ wg with ⟨%γwg, Hwg⟩
  imod sync.tokJoinL.init checkRoundN 0 wg_ptr γwg ⊤
    (by have := ThreadBoundLe.le (GF := GF) (2 ^ 30); omega) $$ Hwg with Hwg
  ihave Hown : histOwn «$r0_ptr» (ρ + 1) 1 $$ [Hw Hcw]
  · unfold histOwn histView histCommit
    isplitl [Hw]
    · iexists γr; iframe Hhist Hw
    · iexists γr; iframe Hhist Hcw
  ihave Hwg := sync.tokJoinL.ownAdder_wand (cliRest «$r0_ptr» (ρ + 1) 1) checkRoundN 0 wg_ptr 0
    iprop(True) $$ [] Hwg
  · iintro _; unfold cliRest; ileft; ipureintro; rfl
  ihave HL : (∃ (n : Nat) (q : Qp), "Hown" ∷ histOwn «$r0_ptr» (ρ + 1) q ∗
      "Hwg" ∷ sync.tokJoinL.ownAdder checkRoundN 0 wg_ptr n (cliRest «$r0_ptr» (ρ + 1) q) ∗
      "Htok" ∷ levelTok 0 : IProp GF) $$ [Hown Hwg Htok]
  · iexists 0, 1; iframe
  ipersist d
  ipersist h
  wp_for HL
  wp_apply (sync.tokJoinL.WaitGroup.wp_Add_of wp_Add (histOwn «$r0_ptr» (ρ + 1) q.half)
    checkRoundN 0 wg_ptr n _) $$ [Hwg Htok] as ⟨Hwg, Hpend⟩
  · iframe
  ihave Hown : histOwn «$r0_ptr» (ρ + 1) (q.half + q.half) $$ [Hown]
  · rw [Qp.half_add_half]; iexact Hown
  icases (histOwn_split «$r0_ptr» (ρ + 1) q.half q.half).1 $$ Hown with ⟨Hown, Hc⟩
  wp_apply (sync.tokJoinL.wp_fork checkRoundN 0 wg_ptr (histOwn «$r0_ptr» (ρ + 1) q.half) _ _
    (fun _ _ => CoPset.mem_full)) $$ [Hpend] [Hc]
  · iexact Hpend
  · iintro Hdone Hrest
    (try wp_auto)
    wp_apply wp_client d «$r0_ptr» (ρ + 1) q.half $$ [Hc] as Hc
    · iframe Hc Ha
    (try wp_auto)
    wp_apply (sync.tokJoinL.WaitGroup.wp_Done_of wp_Done checkRoundN 0 wg_ptr _) $$ [Hdone Hc]
      as Htok0
    · iframe
    ihave Htt := (threadTok_level0 (GF := GF)).2 $$ [Htok0 Hrest]
    · iframe
    iframe Htt
    try itrivial
  iintro Htok
  (try wp_auto)
  ihave Hwg := sync.tokJoinL.ownAdder_wand (cliRest «$r0_ptr» (ρ + 1) q.half) checkRoundN 0 wg_ptr
    (n + 1) _ $$ [] Hwg
  · iintro H; iapply cliRest_step; iexact H
  wp_apply wp_Intn (W64 4) $$ [] as %x %Hx
  · ipureintro; decide
  wp_if_destruct
  · wp_for_post
    irename Hlc2 => Hlc0
    -- the clients joined: the whole handle back
    wp_apply (lc := 2) (sync.tokJoinL.WaitGroup.wp_Wait_of wp_Wait checkRoundN 0 wg_ptr (n + 1) _)
      $$ [$Hwg] as ⟨Hres, -⟩
    imod lc_fupd_elim_later $$ Hlc1 Hres with Hres
    ihave Hown := cliRest_done «$r0_ptr» (ρ + 1) q.half $$ [Hres Hown]
    · iframe
    unfold histOwn histView histCommit
    icases Hown with ⟨⟨%γ1, #Hh1, Hw⟩, ⟨%γ2, #Hh2, Hcw⟩⟩
    ihave %E1 := isHist_agree «$r0_ptr» (ρ + 1) γr γ1 $$ [Hhist Hh1]
    · iframe Hhist Hh1
    ihave %E2 := isHist_agree «$r0_ptr» (ρ + 1) γr γ2 $$ [Hhist Hh2]
    · iframe Hhist Hh2
    subst E1 E2
    -- the commits sealed, and the log read after the seal
    iapply fupd_wp
    imod hist_seal ⊤ (fun _ _ => CoPset.mem_full) (ρ + 1) «$r0_ptr» γr
      $$ [$Hlc0 $Hinv $Hw $Hcw $Hs1] with ⟨%ops0, %pre, Hw, Hs1, #Hpre⟩
    ihave #Hpok := opRecs_recOk (ρ + 1) ops0 pre $$ Hpre
    imod read_es0 ⊤ (fun _ _ => CoPset.mem_full) (ρ + 1) es_a pre $$ [$Hlc2 $Hlog $Hda $Hpok]
      with ⟨%es0, #Hd0, %Hpa0, #Hset⟩
    imodintro
    wp_apply (lc := 3) wp_audit d «$r0_ptr» (ρ + 1) 1 es0 $$ [Hw] as %l ⟨Hv, %es, Hso, #Hde, %Hpe⟩
    · iframe Ha Hd0; unfold histView; iexists γr; iframe Hhist Hw
    unfold histView
    icases Hv with ⟨%γ3, #Hh3, Hw⟩
    ihave %E3 := isHist_agree «$r0_ptr» (ρ + 1) γr γ3 $$ [Hhist Hh3]
    · iframe Hhist Hh3
    subst E3
    imod stateOwn_persist l (stEnd es) $$ Hso with #Hse
    iapply fupd_wp
    imod hist_close (ρ + 1) «$r0_ptr» γr pre $$ [$Hlc1 $Hinv $Hw $Hs1]
      with ⟨%c', %sl, %ops, %abs, %I, %post, Hops, #Hsl, Hcur, #Hrecs, Htoks, HI, #Hpost, %Hfacts⟩
    obtain ⟨hc', hcb, hob, hI, hpre, hIpp⟩ := Hfacts
    -- the round's facts
    have hkp : sint.nat k = ps.length := by
      have := Hxl.1; have := Hxl.2; rw [← Hpl]; word
    rw [hkp, List.take_length]
    ihave %hnd := recToks_nodup abs $$ Htoks
    icases Hiss with #Hiss
    ihave #Hrok := opRecs_recOk (ρ + 1) ops abs $$ Hrecs
    imod round_facts ρ c' rounds γr ps es_a es abs I Hlen Hold hI hcb hnd
      $$ [$Hlc2 $Hlc3 $Hlog $Hclk $Hcur $Hrounds $Hcl $HI $Hiss $Hrok $Hda $Hde]
      with ⟨Hcur, Hrounds, Hcl, HI, %Hrf⟩
    obtain ⟨evs, callOf, decided, Hrf, Hese⟩ := Hrf
    imodintro
    -- the check
    wp_apply wp_modelFrom r.start' (stEnd es_a) $$ [] as %m #Hm
    · iframe Hst
    ihave %Htl := opRecs_times (ρ + 1) ops abs $$ Hrecs
    ihave Hio := opsIoOk_of (ρ + 1) ops abs (stEnd es_a) $$ Hrecs
    icases Hio with ⟨Hio, %Hdag⟩
    ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    ihave #Hcc := context.isClosedchanInit_of_init $$ Pctx
    have Hhok : HistOk ops := by
      unfold HistOk
      refine ⟨by have := hob; have := Hrb; omega, ?_⟩
      intro o ho
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      have hja : j < abs.length := Htl.1 ▸ hj
      obtain ⟨h1, h2⟩ := Htl.2 j _ abs[j] (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hja)
      rw [h1, h2]
      exact_mod_cast Hrf.call_le_ret _ (List.getElem_mem hja)
    wp_apply wp_CheckOperations _ (etcdapiS (GF := GF) (decOfHist ops (abs.map fun r => (r.t, r.out)))
      (stEnd es_a)) m sl ops DFrac.discard $$ [Hio] as %b %Hb
    · iframe Hio Hsl Hcc
      isplitr
      · iapply Hm
      ipureintro; exact Hhok
    have Hbt : b = true := Hb.2 (linearizable_viaDec Hdag (Hlaw _ _ _ _ _ _ Hrf))
    subst Hbt
    (try wp_auto)
    -- the next round's pending transactions: the unknown commits
    ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
    ihave #Hnil' := ownSlice_nil (V := ETxn) (GF := GF) DFrac.discard
    ihave Hpc := ownSliceCap_nil (V := ETxn) (GF := GF)
    ihave HN : (∃ (k : w64) (ov : Operation) (nv : ERound) (ys : List ETxn),
        "i" ∷ i_ptr ↦ k ∗ "o" ∷ o_ptr ↦ ov ∗ "next" ∷ next_ptr ↦ nv ∗
        "%Hnv" ∷ ⌜nv.start' = l⌝ ∗
        "Hpv" ∷ nv.pending' ↦*□ ys ∗ "Hpc" ∷ ownSliceCap ETxn nv.pending' (DFrac.own 1) ∗
        "Hys" ∷ ([∗list] x;p ∈ ys;keepPs (abs.take (sint.nat k)),
          txnOwn DFrac.discard x p.2 ∗ ⌜p.2.writable = true ∧ p.2.commit = true⌝ ∗
          (askedCommit p.1 p.2 ∨ noCommit p.1) ∗ recTok p.1) ∗
        "Htoks" ∷ ([∗list] r ∈ abs.drop (sint.nat k), recTok r.tok) ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z sl.len⌝ : IProp GF) $$ [i o next Htoks Hpc]
    · iexists W64 0, _, _, []
      iframe
      try rw [show sint.nat (W64 0) = 0 from rfl]
      try rw [List.drop_zero]
      try rw [List.take_zero]
      try iframe
      isplitr
      · ipureintro; rfl
      isplitr
      · iexact Hnil'
      isplitl [Hpc]
      · iexact Hpc
      isplitr
      · simp only [keepPs, List.filter_nil, List.map_nil]
        iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
      ipureintro; exact ⟨by decide, Hsll.2⟩
    wp_for HN
    wp_if_destruct
    · have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len := ⟨Hk.1, Hif⟩
      have hkl : sint.nat k < ops.length := by rw [Hsll.1]; word
      have hka : sint.nat k < abs.length := Htl.1 ▸ hkl
      simp only [Hb', _root_.and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index sl (sint.Z k) ops DFrac.discard ops[sint.nat k] Hk.1) $$ [] as -
      · iframe #; ipureintro; exact List.getElem?_eq_getElem hkl
      ihave #Hor := BigSepL2.bigSepL2_lookup (Φ := fun _ o r => opRec (GF := GF) (ρ + 1) o r)
        (List.getElem?_eq_getElem hkl) (List.getElem?_eq_getElem hka) $$ Hrecs
      unfold opRec
      icases Hor with ⟨#Hio, -, #Hrk⟩
      unfold ioRep
      icases Hio with ⟨%x, %y, %Hxy, #Hx, #Hy⟩
      ihave %Hxw : ⌜x.Writable' = abs[sint.nat k].t.writable ∧ x.Commit' = abs[sint.nat k].t.commit⌝ $$ [Hx]
      · unfold txnOwn; icases Hx with ⟨-, %h⟩; ipureintro; exact h
      ihave %Hyk : ⌜y.Known' = abs[sint.nat k].out.known⌝ $$ [Hy]
      · unfold outOwn; icases Hy with ⟨%h, -⟩; ipureintro; exact h
      (try wp_auto)
      rw [Hxy.1]
      (try simp only [boxTxn, interface.mkOk])
      (try wp_auto)
      (try rw [Hxy.2])
      (try simp only [boxOut, interface.mkOk])
      (try wp_auto)
      rw [Hyk]
      obtain ⟨hW, hC⟩ := Hxw
      rw [List.drop_eq_getElem_cons hka]
      icases BigSepL.bigSepL_cons.1 $$ Htoks with ⟨Htk, Htoks⟩
      have hs := sint_nat_succ_of_lt k sl.len Hk.1 Hif
      have hk' := sint_succ_le_of_lt k sl.len Hk.1 Hif
      have htake : abs.take (sint.nat k + 1) = abs.take (sint.nat k) ++ [abs[sint.nat k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hka, Option.toList_some]
      cases hk : abs[sint.nat k].out.known
      · cases hw : abs[sint.nat k].t.writable
        · (try wp_auto); (try simp only [hW, hC, hw]); (try wp_auto); (try simp only [hW, hC, hw]); (try wp_auto)
          wp_for_post
          iframe
          iexists k + W64 1, ops[sint.nat k], nv, ys
          rw [hs, htake, keepPs_snoc, if_neg (by simp [hw]), List.append_nil]
          iframe
          ipureintro; exact ⟨Hnv, hk'⟩
        · cases hc : abs[sint.nat k].t.commit
          · (try wp_auto); (try simp only [hW, hC, hw, hc]); (try wp_auto); (try simp only [hW, hC, hw, hc]); (try wp_auto)
            wp_for_post
            iframe
            iexists k + W64 1, ops[sint.nat k], nv, ys
            rw [hs, htake, keepPs_snoc, if_neg (by simp [hc]), List.append_nil]
            iframe
            ipureintro; exact ⟨Hnv, hk'⟩
          · (try wp_auto); (try simp only [hW, hC, hw, hc]); (try wp_auto); (try simp only [hW, hC, hw, hc]); (try wp_auto)
            wp_apply wp_slice_literal (V := ETxn) [x]
            isplitr
            · ipureintro; rfl
            iintro %sl1 ⟨Hsl1, -⟩
            wp_apply (wp_slice_append_persistent (V := ETxn) nv.pending' ys _ [x] _) $$ [Hpv Hpc Hsl1]
              as %pv2 ⟨Hpv2, Hpc2, -⟩
            · iframe
            (try wp_auto)
            wp_for_post
            ihave HN' : (∃ (k : w64) (ov : Operation) (nv : ERound) (ys : List ETxn),
                "i" ∷ i_ptr ↦ k ∗ "o" ∷ o_ptr ↦ ov ∗ "next" ∷ next_ptr ↦ nv ∗
                "%Hnv" ∷ ⌜nv.start' = l⌝ ∗
                "Hpv" ∷ nv.pending' ↦*□ ys ∗ "Hpc" ∷ ownSliceCap ETxn nv.pending' (DFrac.own 1) ∗
                "Hys" ∷ ([∗list] x;p ∈ ys;keepPs (abs.take (sint.nat k)),
                  txnOwn DFrac.discard x p.2 ∗ ⌜p.2.writable = true ∧ p.2.commit = true⌝ ∗
                  (askedCommit p.1 p.2 ∨ noCommit p.1) ∗ recTok p.1) ∗
                "Htoks" ∷ ([∗list] r ∈ abs.drop (sint.nat k), recTok r.tok) ∗
                "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z sl.len⌝ : IProp GF) $$ [i o next Hpv2 Hpc2 Hys Htk Htoks]
            · iexists k + W64 1, ops[sint.nat k], { nv with pending' := pv2 }, ys ++ [x]
              rw [hs, htake, keepPs_snoc, if_pos (by simp [hk, hw, hc])]
              unfold named
              isplitl [i]
              · iexact i
              isplitl [o]
              · iexact o
              isplitl [next]
              · iexact next
              isplitr
              · ipureintro; exact Hnv
              isplitl [Hpv2]
              · iexact Hpv2
              isplitl [Hpc2]
              · iexact Hpc2
              isplitl [Hys Htk]
              · iapply BigSepL2.bigSepL2_snoc.2
                iframe Hys
                unfold recOk
                icases Hrk with ⟨-, #Hd, -⟩
                isplitr
                · iexact Hx
                isplitr
                · ipureintro; exact ⟨hw, hc⟩
                iframe Htk
                icases Hd with (⟨-, #Ha⟩ | #Hn)
                · ileft; iexact Ha
                · iright; iexact Hn
              isplitl [Htoks]
              · iexact Htoks
              ipureintro; exact hk'
            iframe
      · (try wp_auto); (try simp only [hW, hC]); (try wp_auto); (try simp only [hW, hC]); (try wp_auto)
        wp_for_post
        iframe
        iexists k + W64 1, ops[sint.nat k], nv, ys
        rw [hs, htake, keepPs_snoc, if_neg (by simp [hk]), List.append_nil]
        iframe
        ipureintro; exact ⟨Hnv, hk'⟩
    -- the next round's invariant
    have hkn : sint.nat k = abs.length := by
      have h1 := Hsll.1; have h2 := Hsll.2; have h3 := Hk
      have : sint.nat k = ops.length := by rw [h1]; word
      exact this.trans Htl.1
    have hps' : ∀ r ∈ pre, r.out.known = false → r.t.writable = true → r.t.commit = true →
        r.tok ∈ (keepPs (abs.take (sint.nat k))).map Prod.fst := by
      intro r hr hk0 hw hc
      rw [hkn, List.take_length]
      simp only [keepPs, List.map_map]
      exact List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hpre.subset hr, by simp [hk0, hw, hc]⟩, rfl⟩
    have ha : nCommits es_a ≤ nCommits es := nCommits_prefix (Hpa0.trans Hpe)
    have ha0 : nCommits es0 ≤ nCommits es := nCommits_prefix Hpe
    have hclk : ∀ e ∈ es, (evClk e).1 ≤ ρ + 1 := fun e he => Hrf.now e (Hese.subset he)
    ihave Hncl := next_closed rounds γr ps (keepPs (abs.take (sint.nat k))) (nCommits es_a)
      (nCommits es0) (nCommits es) I pre post ha ha0 hIpp hps' $$ [Hcl HI]
    · iframe Hcl HI Hiss Hpost Hset
    iapply HΦ
    iframe Htok
    iexists es, keepPs (abs.take (sint.nat k)), rounds ++ [γr], c'
    rw [Hnv]
    iframe Hse Hde Hrounds Hncl Hcur
    isplitr
    · ipureintro; exact hclk
    isplitl [Hpv Hys]
    · iexists ys
      iframe Hpv Hys
    ipureintro; simp [Hlen]
  · wp_for_post
    iframe
    iexists n + 1, q.half
    iframe

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
