/-
Lean-first (no Rocq counterpart).

The proof of `oneShot`: as `defrag`'s (`defrag.lean`), with the request `OneShotReq t r` (by `How`), its
token (`tok_issue_avoid` with its `histCommit` and the decision to commit, `tok_askCommit`, for a writable
transaction that commits, else a view's token, `tok_issue_view_avoid`, never asking), and the
answer decoded: a transaction's answer (`ansFor_oneShot`), its code, count and results read back (`dec.result`);
on a success (`txnGood`) the token's event, before the return (`knownEvB`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.oneShot
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__bool1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__op
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__u64
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__result
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.failed
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ClientLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dial
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.history__now
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.history__add
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.roundTrip
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__byte1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__u64
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__byte1
public import Net.Spec.net.Conn__Close
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas

@[expose] public section

-- Build speed: the unused-variables linter cost 0.9s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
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

/-- The answered event of a fresh token (none of `es0`'s) is in a prefix extending `es0`, of two
comparable prefixes. -/
private theorem prefix_of_fresh {tok : Tok} {t : TxnA} {rs : List ResA} {es es0 : List Ev} {τ : Clk}
    (hk : knownEvP tok t rs es τ) (hf : tok.h ∉ es0.map (fun e => (evTok e).h))
    (hc : es0 <+: es ∨ es <+: es0) : es0 <+: es := by
  rcases hc with h | h
  · exact h
  · exfalso
    obtain ⟨es1, -, rfl⟩ := hk
    apply hf
    refine List.mem_map.2 ⟨_, h.subset (List.mem_append_right _ (List.mem_singleton_self _)), ?_⟩
    split <;> rfl

set_option maxHeartbeats 4000000 in
theorem oneShot.wp_proof (wp_dial : dial.spec (GF := GF) (hG := hG))
    (wp_now : history.now.spec (GF := GF) (hG := hG))
    (wp_roundTrip : roundTrip.spec (GF := GF) (hG := hG))
    (wp_add : history.add.spec (GF := GF) (hG := hG))
    (wp_failed : failed.spec (GF := GF) (hG := hG))
    (wp_ebyte1 : enc.byte1.spec (GF := GF) (hG := hG))
    (wp_ebool1 : enc.bool1.spec (GF := GF) (hG := hG))
    (wp_eu64 : enc.u64.spec (GF := GF) (hG := hG))
    (wp_eop : enc.op.spec (GF := GF) (hG := hG))
    (wp_dbyte1 : dec.byte1.spec (GF := GF) (hG := hG))
    (wp_du64 : dec.u64.spec (GF := GF) (hG := hG))
    (wp_dresult : dec.result.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG)) :
    oneShot.spec (GF := GF) (hG := hG) := by
  intro d h ρ q es0 x t Hhow Hops
  wp_start as ⟨#Ha, Hh, Hhc, #Hd0, #Hx⟩
  ihave ⟨#Hxo, %Hxwc⟩ : (x.Ops' ↦*□ t.ops ∗ ⌜x.Writable' = t.writable ∧ x.Commit' = t.commit⌝ : IProp GF) $$ []
  · unfold txnOwn at *; iexact Hx
  ihave %Hlo := ownSlice_len $$ Hxo
  ihave #Hslots : depSlotsCtx (Gg := hG.goose_globalGS) $$ []
  · ihave #Ha2 := Ha
    unfold etcdapiAddr
    icases Ha2 with ⟨-, #H⟩
    iexact H
  wp_auto_lc 1
  iapply fupd_wp
  unfold histView isHist
  icases Hh with ⟨%γr0, ⟨%Hrb0, #Hround0, #Hmu0, #Hinv0, #Hclk0⟩, Hw0⟩
  imod clk_lb_any $$ [$Hlc1 $Hclk0] with ⟨%τ0, #Hτ0⟩
  imodintro
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  wp_apply wp_dial d $$ [] as %c Hd
  · iframe Ha
  unfold dialed
  icases Hd with ⟨%cn, #Hconn, Hend, Hfresh, Hrdl⟩
  ihave #Hci : connIs (Gg := hG.goose_globalGS) cn $$ [Hend]
  · unfold connEnd
    icases Hend with ⟨Hs, -⟩
    iapply sendTok_connIs $$ Hs
  ihave #Hc0 : (∃ t la ra, ⌜c = interface.mkOk (go.PointerType net.TCPConn.ty) #t⌝ ∗
      net.connAt (GF := GF) t cn false d.Server' la ra) $$ []
  · unfold net.isConn
    icases Hconn with ⟨%t, %la, %ra, %Hct, #Hc⟩
    iexists t, la, ra
    iframe Hc
    ipureintro; exact Hct
  icases Hc0 with ⟨%tc, %la, %ra, %Hct, #Hca⟩
  subst Hct
  try wp_auto
  ihave He : encOwn e_ptr [] $$ [e]
  · unfold encOwn
    iexists _
    iframe
    isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_if_destruct
  rotate_left 1
  wp_if_destruct
  -- a view
  wp_apply wp_ebyte1 $$ [$He] as He
  obtain ⟨r, hdr, hr, hhdr, hb⟩ : ∃ r hdr, OneShotReq t r ∧ encReq r = hdr ++ encOps t.ops ∧
      [] ++ encByte (W8 1) = hdr := by
    rcases Hhow with h0 | ⟨_, hw, hc⟩
    · exact absurd h0 (by assumption)
    · exact ⟨.view t.ops, _, Or.inr ⟨Or.inl rfl, hw, hc⟩, rfl, rfl⟩
  rw [hb]
  rotate_left 1
  -- a shared view
  wp_apply wp_ebyte1 $$ [$He] as He
  obtain ⟨r, hdr, hr, hhdr, hb⟩ : ∃ r hdr, OneShotReq t r ∧ encReq r = hdr ++ encOps t.ops ∧
      [] ++ encByte (W8 2) = hdr := by
    rcases Hhow with h0 | ⟨_, hw, hc⟩
    · exact absurd h0 (by assumption)
    · exact ⟨.shared t.ops, _, Or.inr ⟨Or.inr rfl, hw, hc⟩, rfl, rfl⟩
  rw [hb]
  rotate_left 1
  -- a one-shot transaction
  wp_apply wp_ebyte1 $$ [$He] as He
  wp_apply wp_ebool1 $$ [$He] as He
  wp_apply wp_ebool1 $$ [$He] as He
  obtain ⟨r, hdr, hr, hhdr, hb⟩ : ∃ r hdr, OneShotReq t r ∧ encReq r = hdr ++ encOps t.ops ∧
      [] ++ encByte (W8 0) ++ encBool x.Writable' ++ encBool x.Commit' = hdr :=
    ⟨.txn t.writable t.commit t.ops, _, Or.inl rfl, by rw [Hxwc.1, Hxwc.2]; rfl, rfl⟩
  rw [hb]
  rotate_left 1
  all_goals (
  wp_apply wp_eu64 $$ [$He] as He
  try wp_auto
  ihave HI : (∃ (k : w64) (ov : EOp),
      "i" ∷ i_ptr ↦ k ∗ "op" ∷ op_ptr ↦ ov ∗
      "He" ∷ encOwn e_ptr (hdr ++ encU64 x.Ops'.len ++ ((t.ops.take (sint.nat k)).map encOp).flatten) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z x.Ops'.len⌝ : IProp GF) $$ [i op He]
  · iexists W64 0, _
    rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
    simp only [List.map_nil, List.flatten_nil, List.append_nil]
    iframe
    ipureintro; exact ⟨by decide, Hlo.2⟩
  wp_for HI
  wp_if_destruct
  · have Hif' : sint.Z k < sint.Z x.Ops'.len := by
      first | exact Hif | (have := go.intoVal_inj Hif; simpa using this)
    have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z x.Ops'.len := ⟨Hk.1, Hif'⟩
    list_elem t.ops (sint.nat k) as oo
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index x.Ops' (sint.Z k) t.ops DFrac.discard oo Hk.1 $$ [] as -
    · iframe Hxo; ipureintro; exact Hoo_lookup
    try wp_auto
    wp_apply wp_eop $$ [$He] as He
    try wp_auto
    wp_for_post
    iframe
    iexists k + W64 1, oo
    have hs := sint_nat_succ_of_lt k x.Ops'.len Hk.1 Hif'
    have hk' := sint_succ_le_of_lt k x.Ops'.len Hk.1 Hif'
    rw [hs, List.take_add_one, Hoo_lookup]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    iframe
    ipureintro; exact hk'
  have Hif' : ¬ sint.Z k < sint.Z x.Ops'.len := by
    first | exact Hif | (intro hp; exact Hif (by simp [hp]))
  have Hfv : (#(decide (sint.Z k < sint.Z x.Ops'.len)) : val) = #false := by simp [Hif']
  try simp only [Hfv, _root_.decide_true, ↓reduceIte]
  try wp_auto
  have hk : sint.nat k = t.ops.length := by rw [Hlo.1]; word
  rw [hk, List.take_length]
  have hreq : hdr ++ encU64 x.Ops'.len ++ (t.ops.map encOp).flatten = encReq r := by
    rw [hhdr, encOps, w64_len_of_slice x.Ops' t.ops Hlo, List.append_assoc]
  rw [hreq]
  wp_apply +noauto wp_now h ρ q τ0 $$ [Hw0] as %call ⟨Hh, #Hcall, %Hcallp⟩
  · iframe Hτ0
    unfold histView isHist
    iexists γr0
    iframe Hw0 Hround0 Hmu0 Hinv0 Hclk0
    ipureintro; exact Hrb0
  wp_auto_lc 1
  unfold histView isHist
  icases Hh with ⟨%γr', ⟨%Hrb', #Hround', #Hmu', #Hinv', #Hclk'⟩, Hw⟩
  ihave Hd : dialed (GF := GF) (interface.mkOk (go.PointerType net.TCPConn.ty) #tc) d.Server' $$ [Hend Hfresh Hrdl]
  · unfold dialed
    iexists cn
    iframe Hconn Hend Hfresh Hrdl
  iapply fupd_wp
  ihave Htk : (|={⊤}=> ∃ tok, ⌜tok.h ∉ es0.map (fun e => (evTok e).h)⌝ ∗ ghostVar γr'.w q.half () ∗
      (⌜t.writable = true ∧ t.commit = true⌝ → histCommit h ρ q) ∗ tokCall tok ((ρ, call.toNat) : Clk) ∗
      lpR tok ∗ lpC tok ∗ recTok tok ∗ tokUnrec ρ tok q.half ∗
      (□ (∀ t', ⌜commitTxn [r] = some t'⌝ → askedCommit tok t')) ∗
      ((⌜t.writable = true ∧ t.commit = true⌝ ∗ askedCommit tok t) ∨ noCommit tok) : IProp GF)
      $$ [Hlc1 Hw Hhc]
  · rw [oneShotReq_commit hr]
    by_cases hwc : (t.writable && t.commit) = true
    · have hwc' : t.writable = true ∧ t.commit = true := by simpa using hwc
      ihave Hhc := Hhc $$ %hwc'
      imod tok_issue_avoid (es0.map (fun e => (evTok e).h)) ⊤ (fun _ _ => CoPset.mem_full) ρ h γr' q q
        ((ρ, call.toNat) : Clk) rfl $$ [$Hlc1 $Hinv' $Hround' $Hw $Hhc $Hcall]
        with ⟨%tok, %Htokf, Hw, Hhc, Hf⟩
      unfold tokFresh
      icases Hf with ⟨-, #Htc, HlpR, HlpC, Hund, HrecT, Hunrec⟩
      imod tok_askCommit tok t _ (txnKeepsFits_of_opOk t Hops) $$ [$Hund $Htc] with #Hac
      imodintro
      iexists tok
      isplitr
      · ipureintro; exact Htokf
      iframe Hw HlpR HlpC HrecT Hunrec Htc
      isplitl [Hhc]
      · iintro %_; iexact Hhc
      isplitr
      · imodintro
        iintro %t' %ht'
        rw [if_pos hwc] at ht'
        cases ht'
        iexact Hac
      ileft
      isplitr
      · ipureintro; exact hwc'
      iexact Hac
    · imod tok_issue_view_avoid (es0.map (fun e => (evTok e).h)) ⊤ (fun _ _ => CoPset.mem_full) ρ h γr' q
        ((ρ, call.toNat) : Clk) rfl $$ [$Hlc1 $Hinv' $Hround' $Hw $Hcall] with ⟨%tok, %Htokf, Hw, Hf⟩
      unfold tokFreshV
      icases Hf with ⟨-, #Htc, HlpR, HlpC, #Hnc, HrecT, Hunrec⟩
      imodintro
      iexists tok
      isplitr
      · ipureintro; exact Htokf
      iframe Hw HlpR HlpC HrecT Hunrec Htc Hhc
      isplitr
      · imodintro
        iintro %t' %ht'
        rw [if_neg hwc] at ht'
        cases ht'
      iright; iexact Hnc
  imod Htk with ⟨%tok, %Htokf, Hw, Hhc, #Htc, HlpR, HlpC, HrecT, Hunrec, #Hcm0, #Hdc⟩
  imod conv_register ⊤ (fun _ _ => CoPset.mem_full) _ d.Server' tok ((ρ, call.toNat) : Clk)
    $$ [$Hslots $Hd $HlpR $HlpC $Htc] with ⟨%k, %Hk, Hconv⟩
  imodintro
  try wp_auto
  unfold encOwn
  icases He with ⟨%esl, He, Hesl, Hcap⟩
  try wp_auto
  wp_apply wp_roundTrip _ k [] [] r esl (DFrac.own 1) (by simpa using oneShotReq_ok hr Hops)
      $$ [Hconv Hesl] as %av %ok ⟨Hesl, Hres⟩
  · iframe Hconv Hesl
    unfold commitAsked
    rw [Hk]
    iintro %t0 %Ht0
    iapply Hcm0
    ipureintro; simpa using Ht0
  rcases av with ⟨ab, aok⟩
  simp only [List.nil_append, List.length_nil]
  ihave ⟨%bs, Hb, %Hokeq, #Hans⟩ : (∃ bs, ab ↦* bs ∗ ⌜aok = ok⌝ ∗ □ (⌜aok = true⌝ → ∃ code res,
      ⌜bs = encByte code ++ encResults res⌝ ∗ (⌜txnGood code t.ops res⌝ → knownEv tok t res)) : IProp GF)
      $$ [Hres]
  · icases Hres with (⟨⟨%h1, %h2⟩, ⟨%xa, Hc, Hb, #Hok⟩⟩ | ⟨⟨%h1, %h2⟩, Hb, -⟩)
    · ihave ⟨%code, %res, %Hxa, #Hg⟩ := oneShot_answer hr _ k xa $$ [$Hc $Hok]
      iexists _; iframe Hb
      try simp only at h2
      isplitr
      · ipureintro; rw [h1, h2]
      imodintro; iintro -
      iexists code, res
      isplitr
      · ipureintro; rw [Hxa]; rfl
      rw [← Hk]; iexact Hg
    · iexists _; iframe Hb
      try simp only at h2
      isplitr
      · ipureintro; rw [h1, h2]
      imodintro; iintro %h; rw [h2] at h; cases h
  subst Hokeq
  ihave %HG : ⌜aok = true → ∃ code res, bs = encByte code ++ encResults res⌝ $$ []
  · by_cases hk : aok = true
    · ihave ⟨%code, %res, %hb, -⟩ := Hans $$ %hk
      ipureintro; exact fun _ => ⟨code, res, hb⟩
    · ipureintro; exact fun h => absurd h hk
  ihave %Hbl := ownSlice_len $$ Hb
  have Hbl' : bs.length < 2 ^ 63 := by rw [Hbl.1]; word
  try wp_auto
  ihave Hdec : decOwn a_ptr (DFrac.own 1) bs aok $$ [a Hb]
  · unfold decOwn; iexists ab; iframe
  wp_apply wp_dbyte1 $$ [$Hdec] as %x0 ⟨%rest1, %ok1, Hdec, %Hx0⟩
  have D0 := byte1_step Hx0
  try wp_auto
  wp_apply wp_du64 $$ [$Hdec] as %n ⟨%rest2, %ok2, Hdec, %Hn⟩
  have D1 := u64_step Hn
  try wp_auto
  irename «end» => Hend0
  ihave HI : (∃ (i : w64) (rsl : GoSlice) (xs : List EResult) (ras : List ResA) (rb : List w8) (okc : Bool),
      "i" ∷ i_ptr ↦ i ∗ "rs" ∷ rs_ptr ↦ rsl ∗ "Hxs" ∷ rsl ↦* xs ∗
      "Hrcap" ∷ ownSliceCap EResult rsl (DFrac.own 1) ∗
      "Hras" ∷ ([∗list] r;ra ∈ xs;ras, resOwn (DFrac.own 1) r ra) ∗
      "Hd" ∷ decOwn a_ptr (DFrac.own 1) rb okc ∗
      "%Hinv" ∷ ⌜uint.nat i ≤ uint.nat n ∧ ∀ code res, aok = true → bs = encByte code ++ encResults res →
        okc = true ∧ x0 = code ∧ n = W64 res.length ∧ res.length < 2 ^ 63 ∧ ras = res.take (uint.nat i) ∧
        rb = ((res.drop (uint.nat i)).map encResult).flatten⌝ : IProp GF) $$ [i rs Hdec]
  · iexists W64 0, _, [], [], rest2, ok2
    iframe
    isplitl; · iapply ownSlice_nil
    isplitl; · iapply ownSliceCap_nil
    isplitl; · iapply BigSepL2.bigSepL2_nil.2; iempintro
    ipureintro
    refine ⟨by simp, fun code res hok h => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := results_init D0 D1 Hbl' h
    exact ⟨h2.trans hok, h1, h3, h4, by simp, by simp [h5]⟩
  wp_for HI
  obtain ⟨Hin, Henc⟩ := Hinv
  unfold decOwn
  icases Hd with ⟨%sl, Hd, Hsl⟩
  wp_if_destruct
  · have hin : uint.Z i < uint.Z n := by
      first | exact Hif | (have := go.intoVal_inj Hif; simpa using this)
    try wp_auto
    rcases okc with _ | _
    · -- the flag is down: the loop ends
      rw [ite_eq_right (by simp [intoVal_eq_iff])]
      try wp_auto
      rw [ite_eq_left (by simp)]
      try wp_auto
      have Hfin : ∀ code res, aok = true → bs = encByte code ++ encResults res →
          false = true ∧ x0 = code ∧ n = W64 res.length ∧ res.length < 2 ^ 63 ∧ ras = res :=
        fun code res hk hb => absurd (Henc code res hk hb).1 (by simp)
      iapply fupd_wp
      imod ownSlice_persist _ _ _ $$ Hxs with #Hxs
      imod resOwns_persist _ _ $$ Hras with #Hras
      imodintro
      have hcall := sint_eq_toNat call (by omega)
      cases aok
      · -- no answer
        wp_apply wp_now h ρ q.half ((ρ, call.toNat) : Clk) $$ [Hw] as %ret ⟨Hh, -, %Hretp⟩
        · iframe Hcall
          unfold histView isHist
          iexists γr'
          iframe Hw Hround' Hmu' Hinv' Hclk'
          ipureintro; exact Hrb'
        try wp_auto
        wp_apply wp_add h ρ q.half q.half x _ call (W64 9223372036854775807)
            (Rec.mk tok t call.toNat ⟨false, []⟩ neverN) $$ [Hh HrecT Hunrec] as Hh
        · iframe Hh HrecT Hunrec Hx
          isplitr
          · unfold outOwn resultsOwn
            isplitr
            · ipureintro; first | rfl | trivial | simp
            iexists []
            isplitl
            · iapply ownSlice_nil
            · iapply BigSepL2.bigSepL2_nil.2; iempintro
          isplitr
          · ipureintro; exact ⟨hcall, sint_never⟩
          unfold recOk recOut
          isplitr
          · ileft; iexact Htc
          isplitr
          · iexact Hdc
          simp only [Bool.false_eq_true, ↓reduceIte]
          first | itrivial | (ipureintro; first | rfl | trivial)
        try wp_auto
        wp_apply wp_Close tc cn false d.Server' la ra (fun _ => iprop(True)) $$ [] as %cerr -
        · iframe Hca
          imod close_au (Gg := hG.goose_globalGS) cn false $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
          imodintro
          iexists st, dd
          iframe Hst Hd
          iintro %res %st' %d' %Hco Hst' Hd'
          imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
          imodintro
          itrivial
        try wp_auto
        iapply HΦ
        rw [Qp.half_add_half]
        isplitl [Hh]
        · unfold histView isHist; iexact Hh
        isplitl [Hhc]
        · iexact Hhc
        iexists ⟨false, []⟩
        isplitr
        · unfold outOwn resultsOwn
          isplitr
          · ipureintro; first | rfl | trivial | simp
          iexists []
          isplitl
          · iapply ownSlice_nil
          · iapply BigSepL2.bigSepL2_nil.2; iempintro
        iintro %hk; cases hk
      · ihave ⟨%code, %res, %hb, #Hg⟩ := Hans $$ %rfl
        exfalso; exact Bool.false_ne_true (Hfin code res rfl hb).1
    · rw [ite_eq_left (by simp)]
      try wp_auto
      ihave Hd : decOwn a_ptr (DFrac.own 1) rb true $$ [Hd Hsl]
      · unfold decOwn; iexists sl; iframe
      wp_apply wp_dresult $$ [$Hd] as %xr ⟨%r2, %o2, %ra, Hd, Hra, %D2⟩
      try wp_auto
      wp_apply wp_slice_literal (V := EResult) [xr]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      wp_apply wp_slice_append $$ [$Hxs $Hrcap $Hsl2] as %rsl' ⟨Hxs, Hrcap, -⟩
      try wp_auto
      wp_for_post
      iframe
      iexists i + W64 1, rsl', xs ++ [xr], ras ++ [ra], r2, o2
      iframe
      isplitr
      · iapply BigSepL2.bigSepL2_nil.2; iempintro
      isplitl [Hd]
      · unfold decOwn; iexact Hd
      ipureintro
      have hs := uint_nat_succ_of_ltw i n hin
      have hlt := uint_nat_lt_of_Z i n hin
      rw [hs]
      refine ⟨by omega, fun code res hok h => ?_⟩
      obtain ⟨hokc, hx0, hn, hy, he, hr⟩ := Henc code res hok h
      have hk : uint.nat i < res.length := by
        rw [← uint_nat_W64_len res hy, ← hn]; exact hlt
      rw [flat_drop_succ res _ hk] at hr
      obtain ⟨h1, h2, h3⟩ := D2.2.2 _ _ rfl hr
      refine ⟨h3, hx0, hn, hy, ?_, h2⟩
      rw [he, h1, List.take_add_one, List.getElem?_eq_getElem hk]; rfl
  · have hin : uint.nat i = uint.nat n := by
      have : ¬ uint.Z i < uint.Z n := by
        first | exact Hif | (intro hp; exact Hif (by simp [hp]))
      word
    try simp only [show (#false : val) ≠ #true from fun h => absurd (go.intoVal_inj h) (by decide),
      decide_false, Bool.false_eq_true, ↓reduceIte]
    try simp only [_root_.decide_true, ↓reduceIte]
    try wp_auto
    have Hfin : ∀ code res, aok = true → bs = encByte code ++ encResults res →
        okc = true ∧ x0 = code ∧ n = W64 res.length ∧ res.length < 2 ^ 63 ∧ ras = res := by
      intro code res hk hb
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := Henc code res hk hb
      refine ⟨h1, h2, h3, h4, ?_⟩
      have : uint.nat i = res.length := by rw [hin, h3]; exact uint_nat_W64_len res h4
      rw [h5, this, List.take_length]
    iapply fupd_wp
    imod ownSlice_persist _ _ _ $$ Hxs with #Hxs
    imod resOwns_persist _ _ $$ Hras with #Hras
    imodintro
    have hcall := sint_eq_toNat call (by omega)
    cases aok
    · -- no answer
      wp_apply wp_now h ρ q.half ((ρ, call.toNat) : Clk) $$ [Hw] as %ret ⟨Hh, -, %Hretp⟩
      · iframe Hcall
        unfold histView isHist
        iexists γr'
        iframe Hw Hround' Hmu' Hinv' Hclk'
        ipureintro; exact Hrb'
      try wp_auto
      wp_apply wp_add h ρ q.half q.half x _ call (W64 9223372036854775807)
          (Rec.mk tok t call.toNat ⟨false, []⟩ neverN) $$ [Hh HrecT Hunrec] as Hh
      · iframe Hh HrecT Hunrec Hx
        isplitr
        · unfold outOwn resultsOwn
          isplitr
          · ipureintro; first | rfl | trivial | simp
          iexists []
          isplitl
          · iapply ownSlice_nil
          · iapply BigSepL2.bigSepL2_nil.2; iempintro
        isplitr
        · ipureintro; exact ⟨hcall, sint_never⟩
        unfold recOk recOut
        isplitr
        · ileft; iexact Htc
        isplitr
        · iexact Hdc
        simp only [Bool.false_eq_true, ↓reduceIte]
        first | itrivial | (ipureintro; first | rfl | trivial)
      try wp_auto
      wp_apply wp_Close tc cn false d.Server' la ra (fun _ => iprop(True)) $$ [] as %cerr -
      · iframe Hca
        imod close_au (Gg := hG.goose_globalGS) cn false $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
        imodintro
        iexists st, dd
        iframe Hst Hd
        iintro %res %st' %d' %Hco Hst' Hd'
        imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
        imodintro
        itrivial
      try wp_auto
      iapply HΦ
      rw [Qp.half_add_half]
      isplitl [Hh]
      · unfold histView isHist; iexact Hh
      isplitl [Hhc]
      · iexact Hhc
      iexists ⟨false, []⟩
      isplitr
      · unfold outOwn resultsOwn
        isplitr
        · ipureintro; first | rfl | trivial | simp
        iexists []
        isplitl
        · iapply ownSlice_nil
        · iapply BigSepL2.bigSepL2_nil.2; iempintro
      iintro %hk; cases hk
    · ihave ⟨%code, %res, %hb, #Hg⟩ := Hans $$ %rfl
      obtain ⟨hokc, hx0, hn, hy, hras⟩ := Hfin code res rfl hb
      subst hokc
      subst code
      subst n
      subst res
      by_cases hgood : txnGood x0 t.ops ras
      · ihave ⟨%es, %τ, #Hdur, #Hτ, %Hkp⟩ : (∃ es τ, evDur es ∗ clkLb τ ∗ ⌜knownEvP tok t ras es τ⌝ : IProp GF) $$ []
        · ihave H := Hg $$ %hgood
          unfold knownEv; iexact H
        ihave %Hcmp := evDur_cmp (GF := GF) es0 es $$ Hd0 Hdur
        have Hpre := prefix_of_fresh Hkp Htokf Hcmp
        wp_apply wp_now h ρ q.half τ $$ [Hw] as %ret ⟨Hh, -, %Hretp⟩
        · iframe Hτ
          unfold histView isHist
          iexists γr'
          iframe Hw Hround' Hmu' Hinv' Hclk'
          ipureintro; exact Hrb'
        ihave #HKB : (⌜txnGood x0 t.ops ras⌝ → knownEvB tok t ras (ρ, ret.toNat) ∗
            ∃ (es : List Ev) (τ : Clk), evDur es ∗ clkLb τ ∗ ⌜knownEvP tok t ras es τ ∧ es0 <+: es⌝ : IProp GF) $$ []
        · iintro -
          isplitr
          · unfold knownEvB; iexists es, τ; iframe Hdur; ipureintro; exact ⟨Hkp, Hretp.2⟩
          · iexists es, τ; iframe Hdur Hτ; ipureintro; exact ⟨Hkp, Hpre⟩
        have hret := sint_eq_toNat ret (by omega)
        try wp_auto
        wp_if_destruct
        · try wp_auto
          wp_if_destruct
          · have hlen : x.Ops'.len = W64 ras.length := by assumption
            try wp_auto
            wp_apply wp_failed _ ras DFrac.discard $$ [] as %b ⟨-, %Hb⟩
            · unfold resultsOwn; iexists xs; iframe Hxs Hras
            wp_if_destruct
            · try wp_auto
              have hg : txnGood cOK t.ops ras := by
                refine ⟨rfl, ?_, fun r hr hc => ?_⟩
                · have h1 := Hlo.1
                  have h2 : sint.nat x.Ops'.len = ras.length := by rw [hlen]; word
                  omega
                · have := Hb.2 ⟨r, hr, hc⟩; simp_all
              ihave ⟨#Hkb, #Hke⟩ := HKB $$ %hg
              wp_apply wp_add h ρ q.half q.half x _ call ret
                  (Rec.mk tok t call.toNat ⟨true, ras⟩ ret.toNat) $$ [Hh HrecT Hunrec] as Hh
              · iframe Hh HrecT Hunrec Hx
                isplitr
                · unfold outOwn resultsOwn
                  isplitr
                  · ipureintro; first | rfl | trivial | simp
                  iexists xs; iframe Hxs Hras
                isplitr
                · ipureintro; exact ⟨hcall, hret⟩
                unfold recOk recOut
                isplitr
                · ileft; iexact Htc
                isplitr
                · iexact Hdc
                simp only [↓reduceIte]
                ileft; iexact Hkb
              try wp_auto
              wp_apply wp_Close tc cn false d.Server' la ra (fun _ => iprop(True)) $$ [] as %cerr -
              · iframe Hca
                imod close_au (Gg := hG.goose_globalGS) cn false $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
                imodintro
                iexists st, dd
                iframe Hst Hd
                iintro %res %st' %d' %Hco Hst' Hd'
                imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
                imodintro
                itrivial
              try wp_auto
              iapply HΦ
              rw [Qp.half_add_half]
              isplitl [Hh]
              · unfold histView isHist; iexact Hh
              isplitl [Hhc]
              · iexact Hhc
              iexists ⟨true, ras⟩
              isplitr
              · unfold outOwn resultsOwn
                isplitr
                · ipureintro; first | rfl | trivial | simp
                iexists xs; iframe Hxs Hras
              iintro -
              iexists tok
              iexact Hke
            · try wp_auto
              wp_apply wp_add h ρ q.half q.half x _ call (W64 9223372036854775807)
                  (Rec.mk tok t call.toNat ⟨false, []⟩ neverN) $$ [Hh HrecT Hunrec] as Hh
              · iframe Hh HrecT Hunrec Hx
                isplitr
                · unfold outOwn resultsOwn
                  isplitr
                  · ipureintro; first | rfl | trivial | simp
                  iexists []
                  isplitl
                  · iapply ownSlice_nil
                  · iapply BigSepL2.bigSepL2_nil.2; iempintro
                isplitr
                · ipureintro; exact ⟨hcall, sint_never⟩
                unfold recOk recOut
                isplitr
                · ileft; iexact Htc
                isplitr
                · iexact Hdc
                simp only [Bool.false_eq_true, ↓reduceIte]
                first | itrivial | (ipureintro; first | rfl | trivial)
              try wp_auto
              wp_apply wp_Close tc cn false d.Server' la ra (fun _ => iprop(True)) $$ [] as %cerr -
              · iframe Hca
                imod close_au (Gg := hG.goose_globalGS) cn false $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
                imodintro
                iexists st, dd
                iframe Hst Hd
                iintro %res %st' %d' %Hco Hst' Hd'
                imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
                imodintro
                itrivial
              try wp_auto
              iapply HΦ
              rw [Qp.half_add_half]
              isplitl [Hh]
              · unfold histView isHist; iexact Hh
              isplitl [Hhc]
              · iexact Hhc
              iexists ⟨false, []⟩
              isplitr
              · unfold outOwn resultsOwn
                isplitr
                · ipureintro; first | rfl | trivial | simp
                iexists []
                isplitl
                · iapply ownSlice_nil
                · iapply BigSepL2.bigSepL2_nil.2; iempintro
              iintro %hk; cases hk
          · try wp_auto
            wp_apply wp_add h ρ q.half q.half x _ call (W64 9223372036854775807)
                (Rec.mk tok t call.toNat ⟨false, []⟩ neverN) $$ [Hh HrecT Hunrec] as Hh
            · iframe Hh HrecT Hunrec Hx
              isplitr
              · unfold outOwn resultsOwn
                isplitr
                · ipureintro; first | rfl | trivial | simp
                iexists []
                isplitl
                · iapply ownSlice_nil
                · iapply BigSepL2.bigSepL2_nil.2; iempintro
              isplitr
              · ipureintro; exact ⟨hcall, sint_never⟩
              unfold recOk recOut
              isplitr
              · ileft; iexact Htc
              isplitr
              · iexact Hdc
              simp only [Bool.false_eq_true, ↓reduceIte]
              first | itrivial | (ipureintro; first | rfl | trivial)
            try wp_auto
            wp_apply wp_Close tc cn false d.Server' la ra (fun _ => iprop(True)) $$ [] as %cerr -
            · iframe Hca
              imod close_au (Gg := hG.goose_globalGS) cn false $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
              imodintro
              iexists st, dd
              iframe Hst Hd
              iintro %res %st' %d' %Hco Hst' Hd'
              imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
              imodintro
              itrivial
            try wp_auto
            iapply HΦ
            rw [Qp.half_add_half]
            isplitl [Hh]
            · unfold histView isHist; iexact Hh
            isplitl [Hhc]
            · iexact Hhc
            iexists ⟨false, []⟩
            isplitr
            · unfold outOwn resultsOwn
              isplitr
              · ipureintro; first | rfl | trivial | simp
              iexists []
              isplitl
              · iapply ownSlice_nil
              · iapply BigSepL2.bigSepL2_nil.2; iempintro
            iintro %hk; cases hk
        · try wp_auto
          wp_apply wp_add h ρ q.half q.half x _ call (W64 9223372036854775807)
              (Rec.mk tok t call.toNat ⟨false, []⟩ neverN) $$ [Hh HrecT Hunrec] as Hh
          · iframe Hh HrecT Hunrec Hx
            isplitr
            · unfold outOwn resultsOwn
              isplitr
              · ipureintro; first | rfl | trivial | simp
              iexists []
              isplitl
              · iapply ownSlice_nil
              · iapply BigSepL2.bigSepL2_nil.2; iempintro
            isplitr
            · ipureintro; exact ⟨hcall, sint_never⟩
            unfold recOk recOut
            isplitr
            · ileft; iexact Htc
            isplitr
            · iexact Hdc
            simp only [Bool.false_eq_true, ↓reduceIte]
            first | itrivial | (ipureintro; first | rfl | trivial)
          try wp_auto
          wp_apply wp_Close tc cn false d.Server' la ra (fun _ => iprop(True)) $$ [] as %cerr -
          · iframe Hca
            imod close_au (Gg := hG.goose_globalGS) cn false $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
            imodintro
            iexists st, dd
            iframe Hst Hd
            iintro %res %st' %d' %Hco Hst' Hd'
            imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
            imodintro
            itrivial
          try wp_auto
          iapply HΦ
          rw [Qp.half_add_half]
          isplitl [Hh]
          · unfold histView isHist; iexact Hh
          isplitl [Hhc]
          · iexact Hhc
          iexists ⟨false, []⟩
          isplitr
          · unfold outOwn resultsOwn
            isplitr
            · ipureintro; first | rfl | trivial | simp
            iexists []
            isplitl
            · iapply ownSlice_nil
            · iapply BigSepL2.bigSepL2_nil.2; iempintro
          iintro %hk; cases hk
      · wp_apply wp_now h ρ q.half ((ρ, call.toNat) : Clk) $$ [Hw] as %ret ⟨Hh, -, %Hretp⟩
        · iframe Hcall
          unfold histView isHist
          iexists γr'
          iframe Hw Hround' Hmu' Hinv' Hclk'
          ipureintro; exact Hrb'
        ihave #HKB : (⌜txnGood x0 t.ops ras⌝ → knownEvB tok t ras (ρ, ret.toNat) ∗
            ∃ (es : List Ev) (τ : Clk), evDur es ∗ clkLb τ ∗ ⌜knownEvP tok t ras es τ ∧ es0 <+: es⌝ : IProp GF) $$ []
        · iintro %hg; exact absurd hg hgood
        have hret := sint_eq_toNat ret (by omega)
        try wp_auto
        wp_if_destruct
        · try wp_auto
          wp_if_destruct
          · have hlen : x.Ops'.len = W64 ras.length := by assumption
            try wp_auto
            wp_apply wp_failed _ ras DFrac.discard $$ [] as %b ⟨-, %Hb⟩
            · unfold resultsOwn; iexists xs; iframe Hxs Hras
            wp_if_destruct
            · try wp_auto
              have hg : txnGood cOK t.ops ras := by
                refine ⟨rfl, ?_, fun r hr hc => ?_⟩
                · have h1 := Hlo.1
                  have h2 : sint.nat x.Ops'.len = ras.length := by rw [hlen]; word
                  omega
                · have := Hb.2 ⟨r, hr, hc⟩; simp_all
              ihave ⟨#Hkb, #Hke⟩ := HKB $$ %hg
              wp_apply wp_add h ρ q.half q.half x _ call ret
                  (Rec.mk tok t call.toNat ⟨true, ras⟩ ret.toNat) $$ [Hh HrecT Hunrec] as Hh
              · iframe Hh HrecT Hunrec Hx
                isplitr
                · unfold outOwn resultsOwn
                  isplitr
                  · ipureintro; first | rfl | trivial | simp
                  iexists xs; iframe Hxs Hras
                isplitr
                · ipureintro; exact ⟨hcall, hret⟩
                unfold recOk recOut
                isplitr
                · ileft; iexact Htc
                isplitr
                · iexact Hdc
                simp only [↓reduceIte]
                ileft; iexact Hkb
              try wp_auto
              wp_apply wp_Close tc cn false d.Server' la ra (fun _ => iprop(True)) $$ [] as %cerr -
              · iframe Hca
                imod close_au (Gg := hG.goose_globalGS) cn false $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
                imodintro
                iexists st, dd
                iframe Hst Hd
                iintro %res %st' %d' %Hco Hst' Hd'
                imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
                imodintro
                itrivial
              try wp_auto
              iapply HΦ
              rw [Qp.half_add_half]
              isplitl [Hh]
              · unfold histView isHist; iexact Hh
              isplitl [Hhc]
              · iexact Hhc
              iexists ⟨true, ras⟩
              isplitr
              · unfold outOwn resultsOwn
                isplitr
                · ipureintro; first | rfl | trivial | simp
                iexists xs; iframe Hxs Hras
              iintro -
              iexists tok
              iexact Hke
            · try wp_auto
              wp_apply wp_add h ρ q.half q.half x _ call (W64 9223372036854775807)
                  (Rec.mk tok t call.toNat ⟨false, []⟩ neverN) $$ [Hh HrecT Hunrec] as Hh
              · iframe Hh HrecT Hunrec Hx
                isplitr
                · unfold outOwn resultsOwn
                  isplitr
                  · ipureintro; first | rfl | trivial | simp
                  iexists []
                  isplitl
                  · iapply ownSlice_nil
                  · iapply BigSepL2.bigSepL2_nil.2; iempintro
                isplitr
                · ipureintro; exact ⟨hcall, sint_never⟩
                unfold recOk recOut
                isplitr
                · ileft; iexact Htc
                isplitr
                · iexact Hdc
                simp only [Bool.false_eq_true, ↓reduceIte]
                first | itrivial | (ipureintro; first | rfl | trivial)
              try wp_auto
              wp_apply wp_Close tc cn false d.Server' la ra (fun _ => iprop(True)) $$ [] as %cerr -
              · iframe Hca
                imod close_au (Gg := hG.goose_globalGS) cn false $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
                imodintro
                iexists st, dd
                iframe Hst Hd
                iintro %res %st' %d' %Hco Hst' Hd'
                imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
                imodintro
                itrivial
              try wp_auto
              iapply HΦ
              rw [Qp.half_add_half]
              isplitl [Hh]
              · unfold histView isHist; iexact Hh
              isplitl [Hhc]
              · iexact Hhc
              iexists ⟨false, []⟩
              isplitr
              · unfold outOwn resultsOwn
                isplitr
                · ipureintro; first | rfl | trivial | simp
                iexists []
                isplitl
                · iapply ownSlice_nil
                · iapply BigSepL2.bigSepL2_nil.2; iempintro
              iintro %hk; cases hk
          · try wp_auto
            wp_apply wp_add h ρ q.half q.half x _ call (W64 9223372036854775807)
                (Rec.mk tok t call.toNat ⟨false, []⟩ neverN) $$ [Hh HrecT Hunrec] as Hh
            · iframe Hh HrecT Hunrec Hx
              isplitr
              · unfold outOwn resultsOwn
                isplitr
                · ipureintro; first | rfl | trivial | simp
                iexists []
                isplitl
                · iapply ownSlice_nil
                · iapply BigSepL2.bigSepL2_nil.2; iempintro
              isplitr
              · ipureintro; exact ⟨hcall, sint_never⟩
              unfold recOk recOut
              isplitr
              · ileft; iexact Htc
              isplitr
              · iexact Hdc
              simp only [Bool.false_eq_true, ↓reduceIte]
              first | itrivial | (ipureintro; first | rfl | trivial)
            try wp_auto
            wp_apply wp_Close tc cn false d.Server' la ra (fun _ => iprop(True)) $$ [] as %cerr -
            · iframe Hca
              imod close_au (Gg := hG.goose_globalGS) cn false $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
              imodintro
              iexists st, dd
              iframe Hst Hd
              iintro %res %st' %d' %Hco Hst' Hd'
              imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
              imodintro
              itrivial
            try wp_auto
            iapply HΦ
            rw [Qp.half_add_half]
            isplitl [Hh]
            · unfold histView isHist; iexact Hh
            isplitl [Hhc]
            · iexact Hhc
            iexists ⟨false, []⟩
            isplitr
            · unfold outOwn resultsOwn
              isplitr
              · ipureintro; first | rfl | trivial | simp
              iexists []
              isplitl
              · iapply ownSlice_nil
              · iapply BigSepL2.bigSepL2_nil.2; iempintro
            iintro %hk; cases hk
        · try wp_auto
          wp_apply wp_add h ρ q.half q.half x _ call (W64 9223372036854775807)
              (Rec.mk tok t call.toNat ⟨false, []⟩ neverN) $$ [Hh HrecT Hunrec] as Hh
          · iframe Hh HrecT Hunrec Hx
            isplitr
            · unfold outOwn resultsOwn
              isplitr
              · ipureintro; first | rfl | trivial | simp
              iexists []
              isplitl
              · iapply ownSlice_nil
              · iapply BigSepL2.bigSepL2_nil.2; iempintro
            isplitr
            · ipureintro; exact ⟨hcall, sint_never⟩
            unfold recOk recOut
            isplitr
            · ileft; iexact Htc
            isplitr
            · iexact Hdc
            simp only [Bool.false_eq_true, ↓reduceIte]
            first | itrivial | (ipureintro; first | rfl | trivial)
          try wp_auto
          wp_apply wp_Close tc cn false d.Server' la ra (fun _ => iprop(True)) $$ [] as %cerr -
          · iframe Hca
            imod close_au (Gg := hG.goose_globalGS) cn false $$ Hci with ⟨%st, %dd, Hst, Hd, Hk⟩
            imodintro
            iexists st, dd
            iframe Hst Hd
            iintro %res %st' %d' %Hco Hst' Hd'
            imod Hk $$ %res %st' %d' %Hco Hst' Hd' with -
            imodintro
            itrivial
          try wp_auto
          iapply HΦ
          rw [Qp.half_add_half]
          isplitl [Hh]
          · unfold histView isHist; iexact Hh
          isplitl [Hhc]
          · iexact Hhc
          iexists ⟨false, []⟩
          isplitr
          · unfold outOwn resultsOwn
            isplitr
            · ipureintro; first | rfl | trivial | simp
            iexists []
            isplitl
            · iapply ownSlice_nil
            · iapply BigSepL2.bigSepL2_nil.2; iempintro
          iintro %hk; cases hk)
end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
