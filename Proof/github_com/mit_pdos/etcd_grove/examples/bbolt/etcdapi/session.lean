/- Lean-first (no Rocq counterpart).

The proof of `session`: the connection dialed and its close deferred; the call read; a token issued and
the connection registered (`conv_register`); `Begin(w)` (its answer's success: the base `B` and the
session's read event, `ansFor`); each operation a round trip, its result the model's on `B` (`ansFor`'s
`.op` case, `runOpsA_last`), until `rand.Intn`; the decision to commit (`tok_askCommit` or
`tok_noCommit`), the end; the record: known with the commit's event (a writable session that commits)
or the read event (any other), else unknown at `never`; the close.
-/
module

public import Proof.AbstractBullets
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.session
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.randomOp
public import Perennial.Spec.math.rand.Intn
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

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -10% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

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

set_option maxHeartbeats 4000000 in
theorem session.wp_proof (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG))
    (wp_dial : dial.spec (GF := GF) (hG := hG))
    (wp_now : history.now.spec (GF := GF) (hG := hG))
    (wp_roundTrip : roundTrip.spec (GF := GF) (hG := hG))
    (wp_add : history.add.spec (GF := GF) (hG := hG))
    (wp_randomOp : randomOp.spec (GF := GF) (hG := hG))
    (wp_ebyte1 : enc.byte1.spec (GF := GF) (hG := hG))
    (wp_ebool1 : enc.bool1.spec (GF := GF) (hG := hG))
    (wp_eop : enc.op.spec (GF := GF) (hG := hG))
    (wp_dbyte1 : dec.byte1.spec (GF := GF) (hG := hG))
    (wp_dresult : dec.result.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG)) :
    session.spec (GF := GF) (hG := hG) := by
  intro d h ρ q w
  wp_start as ⟨#Ha, Hh⟩
  ihave #Hr : (isPkgInit (PROP := IProp GF) pkg_id.math.rand) $$ []
  · iPkgInit
  ihave #Hslots : depSlotsCtx (Gg := hG.goose_globalGS) $$ []
  · ihave #Ha2 := Ha
    unfold etcdapiAddr
    icases Ha2 with ⟨-, #H⟩
    iexact H
  try wp_auto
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
  icases Hc0 with ⟨%tc, %la, %rra, %Hct, #Hca⟩
  subst Hct
  wp_auto_lc 1
  iapply fupd_wp
  unfold histOwn
  icases Hh with ⟨Hh, Hhc⟩
  unfold histView isHist
  icases Hh with ⟨%γr0, ⟨%Hrb0, #Hround0, #Hmu0, #Hinv0, #Hclk0⟩, Hw0⟩
  imod clk_lb_any $$ [$Hlc1 $Hclk0] with ⟨%τ0, #Hτ0⟩
  imodintro
  wp_apply +noauto wp_now h ρ q τ0 $$ [Hw0] as %call ⟨Hh, #Hcall, %Hcallp⟩
  · iframe Hτ0
    unfold histView isHist
    iexists γr0
    iframe Hw0 Hround0 Hmu0 Hinv0 Hclk0
    ipureintro; exact Hrb0
  wp_auto_lc 1
  have hcall := sint_eq_toNat call (by omega)
  unfold histView isHist
  icases Hh with ⟨%γr', ⟨%Hrb', #Hround', #Hmu', #Hinv', #Hclk'⟩, Hw⟩
  ihave Hd : dialed (GF := GF) (interface.mkOk (go.PointerType net.TCPConn.ty) #tc) d.Server' $$ [Hend Hfresh Hrdl]
  · unfold dialed
    iexists cn
    iframe Hconn Hend Hfresh Hrdl
  iapply fupd_wp
  imod tok_issue ⊤ (fun _ _ => CoPset.mem_full) ρ h γr' q q ((ρ, call.toNat) : Clk) rfl
    $$ [$Hlc1 $Hinv' $Hround' $Hw $Hhc $Hcall] with ⟨%tok, Hw, Hhc, Hf⟩
  unfold tokFresh
  icases Hf with ⟨-, #Htc, HlpR, HlpC, Hund, HrecT, Hunrec⟩
  imod conv_register ⊤ (fun _ _ => CoPset.mem_full) _ d.Server' tok ((ρ, call.toNat) : Clk)
    $$ [$Hslots $Hd $HlpR $HlpC $Htc] with ⟨%k, %Hk, Hconv⟩
  imodintro
  ihave He : encOwn b_ptr [] $$ [b]
  · unfold encOwn
    iexists _
    iframe
    isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply wp_ebyte1 $$ [$He] as He
  wp_apply wp_ebool1 $$ [$He] as He
  unfold encOwn
  icases He with ⟨%esl, He, Hesl, Hcap⟩
  try wp_auto
  wp_apply wp_roundTrip _ k [] [] (.begin w) esl (DFrac.own 1) (by simp [reqsOk, sessOk])
      $$ [Hconv Hesl] as %av %ok ⟨Hesl, Hres⟩
  · iframe Hconv
    rw [show encReq (.begin w) = [] ++ encByte (W8 3) ++ encBool w from rfl]
    iframe Hesl
    unfold commitAsked
    iintro %t0 %Ht0
    cases w <;> simp [commitTxn] at Ht0
  rcases av with ⟨ab, aok⟩
  simp only [List.nil_append, List.length_nil]
  icases Hres with (⟨⟨%h1, %h2⟩, ⟨%xa, Hc, Hb, #Hok⟩⟩ | ⟨⟨%h1, %h2⟩, Hb, -⟩)
  rotate_left 1
  · -- no answer to Begin
    subst h1
    try wp_auto
    imod tok_noCommit tok $$ Hund with #Hnc
    wp_apply wp_add h ρ q.half q.half _ _ call (W64 9223372036854775807)
        (Rec.mk tok ⟨w, [], false⟩ call.toNat ⟨false, []⟩ neverN) $$ [Hw HrecT Hunrec] as Hh
    · iframe HrecT Hunrec
      isplitl [Hw]
      · unfold histView isHist; iexists γr'; iframe Hw Hround' Hmu' Hinv' Hclk'; ipureintro; exact Hrb'
      isplitr
      · unfold txnOwn
        isplitl
        · iapply ownSlice_nil
        · ipureintro; exact ⟨rfl, rfl⟩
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
      · iright; iexact Hnc
      simp only [Bool.false_eq_true, ↓reduceIte]
      first | itrivial | (ipureintro; first | rfl | trivial)
    try wp_auto
    wp_apply wp_Close tc cn false d.Server' la rra (fun _ => iprop(True)) $$ [] as %cerr -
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
    iframe Hhc
    unfold histView isHist
    iexact Hh
  try simp only at h2
  subst h1 h2
  ihave ⟨Hconv, %r0, %Hr0, #Hfor⟩ := convC_ans _ k [.begin w] [xa] 0 xa rfl $$ [$Hc $Hok]
  simp only [List.getElem?_cons_zero, Option.some.injEq] at Hr0
  subst Hr0
  rcases xa with ⟨code, res⟩ | cd | y
  rotate_left 1
  all_goals try (simp only [ansFor]; iexfalso; iexact Hfor)
  simp only [ansFor]
  try wp_auto
  ihave Hdec : decOwn a_ptr (DFrac.own 1) (encAns (.code cd)) true $$ [a Hb]
  · unfold decOwn; iexists ab; iframe
  wp_apply wp_dbyte1 $$ [$Hdec] as %x0 ⟨%rest1, %ok1, Hdec, %Hx0⟩
  simp only [encAns, encByte] at Hx0
  obtain ⟨rfl, rfl, rfl⟩ := Hx0
  try wp_auto
  wp_if_destruct
  rotate_left 1
  · -- Begin failed
    try wp_auto
    imod tok_noCommit tok $$ Hund with #Hnc
    wp_apply wp_add h ρ q.half q.half _ _ call (W64 9223372036854775807)
        (Rec.mk tok ⟨w, [], false⟩ call.toNat ⟨false, []⟩ neverN) $$ [Hw HrecT Hunrec] as Hh
    · iframe HrecT Hunrec
      isplitl [Hw]
      · unfold histView isHist; iexists γr'; iframe Hw Hround' Hmu' Hinv' Hclk'; ipureintro; exact Hrb'
      isplitr
      · unfold txnOwn
        isplitl
        · iapply ownSlice_nil
        · ipureintro; exact ⟨rfl, rfl⟩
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
      · iright; iexact Hnc
      simp only [Bool.false_eq_true, ↓reduceIte]
      first | itrivial | (ipureintro; first | rfl | trivial)
    try wp_auto
    wp_apply wp_Close tc cn false d.Server' la rra (fun _ => iprop(True)) $$ [] as %cerr -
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
    iframe Hhc
    unfold histView isHist
    iexact Hh
  ihave ⟨%B, %es0, %τb, #Hbase, #Hdur0, #Hτb, %HB⟩ := Hfor $$ %rfl
  simp only [Hk]
  unfold decOwn
  icases Hdec with ⟨%dsl, Hda, Hdsl⟩
  try wp_auto
  ihave HI : (∃ (sl : GoSlice) (ops : List EOp) (rsl : GoSlice) (xs : List EResult) (ans : List Ans),
      "txn" ∷ txn_ptr ↦ Txn.mk w sl false (W8 3) ∗ "Hsl" ∷ sl ↦* ops ∗
      "Hcap" ∷ ownSliceCap EOp sl (DFrac.own 1) ∗ "%Hops" ∷ ⌜∀ o ∈ ops, opOk w o⌝ ∗
      "rs" ∷ rs_ptr ↦ rsl ∗ "Hxs" ∷ rsl ↦* xs ∗ "Hrcap" ∷ ownSliceCap EResult rsl (DFrac.own 1) ∗
      "Hras" ∷ ([∗list] r;ra ∈ xs;(runOpsA B w ops).2, resOwn (DFrac.own 1) r ra) ∗
      "Hconv" ∷ convC (interface.mkOk (go.PointerType net.TCPConn.ty) #tc) k
        (.begin w :: ops.map .op) ans : IProp GF) $$ [txn rs Hconv]
  · iexists slice.nil, [], slice.nil, [], [Ans.code (W8 0)]
    iframe
    isplitl; · iapply ownSlice_nil
    isplitl; · iapply ownSliceCap_nil
    isplitr; · ipureintro; simp
    isplitl; · iapply ownSlice_nil
    isplitl; · iapply ownSliceCap_nil
    simp only [named, runOpsA]
    iapply BigSepL2.bigSepL2_nil.2; iempintro
  wp_for HI
  wp_apply wp_Intn (W64 4) as %i %Hi
  · (try iframe Hr); ipureintro; decide
  try wp_auto
  wp_if_destruct
  · wp_apply wp_randomOp w as %o %Ho
    try wp_auto
    wp_apply wp_slice_literal (V := EOp) [o]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl2] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    have Hops' : ∀ o' ∈ ops ++ [o], opOk w o' := by
      intro o' ho'
      rcases List.mem_append.1 ho' with h1 | h1
      · exact Hops o' h1
      · rw [List.mem_singleton] at h1; rw [h1]; exact genOp_opOk w o Ho
    ihave He : encOwn e_ptr [] $$ [e]
    · unfold encOwn
      iexists _
      iframe
      isplitl
      · iapply ownSlice_nil
      · iapply ownSliceCap_nil
    wp_apply wp_ebyte1 $$ [$He] as He
    wp_apply wp_eop $$ [$He] as He
    unfold encOwn
    icases He with ⟨%esl2, He, Hesl2, Hcap2⟩
    try wp_auto
    have hR : (Req.begin w :: ops.map .op) ++ [Req.op o] = Req.begin w :: (ops ++ [o]).map .op := by simp
    wp_apply wp_roundTrip _ k (.begin w :: ops.map .op) ans (.op o) esl2 (DFrac.own 1)
        (by rw [hR]; exact reqsOk_sess Hops') $$ [Hconv Hesl2] as %av %ok2 ⟨Hesl2, Hres⟩
    · iframe Hconv
      rw [show encReq (.op o) = [] ++ encByte (W8 4) ++ encOp o from rfl]
      iframe Hesl2
      unfold commitAsked
      iintro %t0 %Ht0
      rw [hR, commitTxn_ops] at Ht0
      cases Ht0
    rw [hR]
    rcases av with ⟨ab, aok⟩
    icases Hres with (⟨⟨%h1, %h2⟩, ⟨%xa, Hc, Hb, #Hok⟩⟩ | ⟨⟨%h1, %h2⟩, Hb, -⟩)
    rotate_left 1
    · -- no answer to the operation
      try simp only at h2
      subst h1 h2
      ihave Hdec : decOwn a_ptr (DFrac.own 1) [] false $$ [a Hb]
      · unfold decOwn; iexists ab; iframe
      wp_apply wp_dresult $$ [$Hdec] as %xr ⟨%r2, %o2, %ra, Hdec, Hra, %D2⟩
      unfold decOwn
      icases Hdec with ⟨%dsl2, Hda2, Hdsl2⟩
      try wp_auto
      iapply fupd_wp
      imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
      imodintro
      imod tok_noCommit tok $$ Hund with #Hnc
      wp_apply wp_add h ρ q.half q.half _ _ call (W64 9223372036854775807)
          (Rec.mk tok ⟨w, (ops ++ [o]), false⟩ call.toNat ⟨false, []⟩ neverN) $$ [Hw HrecT Hunrec] as Hh
      · iframe HrecT Hunrec
        isplitl [Hw]
        · unfold histView isHist; iexists γr'; iframe Hw Hround' Hmu' Hinv' Hclk'; ipureintro; exact Hrb'
        isplitr
        · unfold txnOwn
          isplitl
          · iexact Hsl
          · ipureintro; exact ⟨rfl, rfl⟩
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
        · iright; iexact Hnc
        simp only [Bool.false_eq_true, ↓reduceIte]
        first | itrivial | (ipureintro; first | rfl | trivial)
      try wp_auto
      wp_for_post
      wp_apply wp_Close tc cn false d.Server' la rra (fun _ => iprop(True)) $$ [] as %cerr -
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
      iframe Hhc
      unfold histView isHist
      iexact Hh
    try simp only at h2
    subst h1 h2
    ihave ⟨Hconv, %r1, %Hr1, #Hfor1⟩ := convC_ans _ k _ _ (Req.begin w :: ops.map .op).length xa
      (by simp) $$ [$Hc $Hok]
    simp only [← hR, List.getElem?_concat_length, Option.some.injEq] at Hr1
    subst Hr1
    rcases xa with ⟨code, res⟩ | cd | y
    rotate_left 2
    all_goals try (simp only [ansFor]; iexfalso; iexact Hfor1)
    simp only [ansFor]
    ihave Hdec : decOwn a_ptr (DFrac.own 1) (encResult y ++ []) true $$ [a Hb]
    · unfold decOwn; iexists ab; rw [List.append_nil]; iframe
    wp_apply wp_dresult $$ [$Hdec] as %xr ⟨%r2, %o2, %ra, Hdec, Hra, %D2⟩
    obtain ⟨rfl, rfl, rfl⟩ := D2.2.2 y [] rfl rfl
    ihave ⟨%Hrc, Hra⟩ : (⌜xr.Code' = ra.code⌝ ∗ resOwn (DFrac.own 1) xr ra : IProp GF) $$ [Hra]
    · unfold resOwn
      icases Hra with ⟨%hh, Hp, Hdp⟩
      isplitr
      · ipureintro; exact hh.1
      isplitr
      · ipureintro; exact hh
      iframe
    unfold decOwn
    icases Hdec with ⟨%dsl2, Hda2, Hdsl2⟩
    try wp_auto
    wp_if_destruct
    · -- the operation failed
      try wp_auto
      iapply fupd_wp
      imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
      imodintro
      imod tok_noCommit tok $$ Hund with #Hnc
      wp_apply wp_add h ρ q.half q.half _ _ call (W64 9223372036854775807)
          (Rec.mk tok ⟨w, (ops ++ [o]), false⟩ call.toNat ⟨false, []⟩ neverN) $$ [Hw HrecT Hunrec] as Hh
      · iframe HrecT Hunrec
        isplitl [Hw]
        · unfold histView isHist; iexists γr'; iframe Hw Hround' Hmu' Hinv' Hclk'; ipureintro; exact Hrb'
        isplitr
        · unfold txnOwn
          isplitl
          · iexact Hsl
          · ipureintro; exact ⟨rfl, rfl⟩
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
        · iright; iexact Hnc
        simp only [Bool.false_eq_true, ↓reduceIte]
        first | itrivial | (ipureintro; first | rfl | trivial)
      try wp_auto
      wp_for_post
      wp_apply wp_Close tc cn false d.Server' la rra (fun _ => iprop(True)) $$ [] as %cerr -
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
      iframe Hhc
      unfold histView isHist
      iexact Hh
    have hne : ra.code ≠ cErr := by
      intro hc; apply (by assumption : ¬ xr.Code' = W8 2); rw [Hrc, hc]; rfl
    ihave ⟨%w', %B', %Hsw, #Hb', %Hlast⟩ := Hfor1 $$ %hne
    simp only [sessW, List.head?_cons, Option.some.injEq] at Hsw
    subst Hsw
    unfold baseIs
    ihave %HBB := mono_list_idx_agree (GF := GF) k.base 0 B B' $$ Hbase Hb'
    subst HBB
    have hlast : (runOpsA B w ops).2 ++ [ra] = (runOpsA B w (ops ++ [o])).2 := by
      apply runOpsA_last
      rw [List.take_of_length_le (by simp), sessOps_begin, sessOps_ops] at Hlast
      exact Hlast
    wp_apply wp_slice_literal (V := EResult) [xr]
    isplitr
    · ipureintro; rfl
    iintro %rsl2 ⟨Hrsl2, -⟩
    wp_apply wp_slice_append $$ [$Hxs $Hrcap $Hrsl2] as %rsl' ⟨Hxs, Hrcap, -⟩
    try wp_auto
    wp_for_post
    iframe
    iexists sl', ops ++ [o], rsl', xs ++ [xr], ans ++ [.res ra]
    iframe
    isplitr
    · ipureintro; exact Hops'
    rw [← hlast]
    iapply BigSepL2.bigSepL2_snoc.2
    iframe
  · have hb : (!decide (i = W64 0)) = false := by
      cases hh : (!decide (i = W64 0))
      · rfl
      · rw [hh] at Hif; exact absurd rfl Hif
    rw [hb, ite_eq_left (by simp)]
    try wp_auto
    wp_if_destruct
    · try wp_auto
      imod tok_noCommit tok $$ Hund with #Hnc
      ihave He : encOwn e_ptr [] $$ [e]
      · unfold encOwn
        iexists _
        iframe
        isplitl
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      wp_apply wp_ebyte1 $$ [$He] as He
      wp_apply wp_ebool1 $$ [$He] as He
      unfold encOwn
      icases He with ⟨%esl3, He, Hesl3, Hcap3⟩
      try wp_auto
      wp_apply wp_roundTrip _ k (.begin false :: ops.map .op) ans (.fin false) esl3 (DFrac.own 1)
          (reqsOk_sess_fin Hops) $$ [Hconv Hesl3] as %av %ok3 ⟨Hesl3, Hres⟩
      · iframe Hconv
        rw [show encReq (.fin false) = [] ++ encByte (W8 5) ++ encBool false from rfl]
        iframe Hesl3
        unfold commitAsked
        iintro %t0 %Ht0
        obtain ⟨hw, hc, rfl⟩ := commitTxn_fin Ht0
        cases hc
      rcases av with ⟨ab, aok⟩
      icases Hres with (⟨⟨%h1, %h2⟩, ⟨%xa, Hc, Hb, #Hok⟩⟩ | ⟨⟨%h1, %h2⟩, Hb, -⟩)
      rotate_left 1
      · -- no answer to the end
        try simp only at h2
        subst h1 h2
        try wp_auto
        ihave Hdec : decOwn a_ptr (DFrac.own 1) [] false $$ [Hda Hb]
        · unfold decOwn; iexists ab; iframe
        wp_apply wp_dbyte1 $$ [$Hdec] as %x0 ⟨%rest1, %ok1, Hdec, %Hx0⟩
        obtain ⟨rfl, rfl, rfl⟩ := Hx0
        unfold decOwn
        icases Hdec with ⟨%dsl3, Hda3, Hdsl3⟩
        try wp_auto
        wp_apply wp_now h ρ q.half ((ρ, call.toNat) : Clk) $$ [Hw] as %ret ⟨Hh, -, %Hretp⟩
        · iframe Hcall
          unfold histView isHist
          iexists γr'
          iframe Hw Hround' Hmu' Hinv' Hclk'
          ipureintro; exact Hrb'
        try wp_auto
        iapply fupd_wp
        imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
        imodintro
        wp_apply wp_add h ρ q.half q.half _ _ call (W64 9223372036854775807)
            (Rec.mk tok ⟨false, ops, false⟩ call.toNat ⟨false, []⟩ neverN) $$ [Hh HrecT Hunrec] as Hh
        · iframe Hh HrecT Hunrec
          isplitr
          · unfold txnOwn
            isplitl
            · iexact Hsl
            · ipureintro; exact ⟨rfl, rfl⟩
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
          · iright; iexact Hnc
          simp only [Bool.false_eq_true, ↓reduceIte]
          first | itrivial | (ipureintro; first | rfl | trivial)
        try wp_auto
        wp_apply wp_Close tc cn false d.Server' la rra (fun _ => iprop(True)) $$ [] as %cerr -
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
        iframe Hhc
        unfold histView isHist
        iexact Hh
      try simp only at h2
      subst h1 h2
      ihave ⟨Hconv, %r1, %Hr1, #Hfor1⟩ := convC_ans _ k _ _ (Req.begin false :: ops.map .op).length xa
        (by simp) $$ [$Hc $Hok]
      simp only [List.getElem?_concat_length, Option.some.injEq] at Hr1
      subst Hr1
      rcases xa with ⟨code, res⟩ | cd | y
      rotate_left 1
      all_goals try (simp only [ansFor]; iexfalso; iexact Hfor1)
      simp only [ansFor]
      try wp_auto
      ihave Hdec : decOwn a_ptr (DFrac.own 1) (encAns (.code cd)) true $$ [Hda Hb]
      · unfold decOwn; iexists ab; iframe
      wp_apply wp_dbyte1 $$ [$Hdec] as %x0 ⟨%rest1, %ok1, Hdec, %Hx0⟩
      simp only [encAns, encByte] at Hx0
      obtain ⟨rfl, rfl, rfl⟩ := Hx0
      unfold decOwn
      icases Hdec with ⟨%dsl3, Hda3, Hdsl3⟩
      try wp_auto
      wp_apply wp_now h ρ q.half τb $$ [Hw] as %ret ⟨Hh, -, %Hretp⟩
      · iframe Hτb
        unfold histView isHist
        iexists γr'
        iframe Hw Hround' Hmu' Hinv' Hclk'
        ipureintro; exact Hrb'
      try wp_auto
      have hret := sint_eq_toNat ret (by omega)
      iapply fupd_wp
      imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
      imod ownSlice_persist _ _ _ $$ Hxs with #Hxs
      imod resOwns_persist _ _ $$ Hras with #Hras
      imodintro
      wp_apply wp_add h ρ q.half q.half _ _ call ret
          (Rec.mk tok ⟨false, ops, false⟩ call.toNat ⟨true, (runOpsA B false ops).2⟩ ret.toNat) $$ [Hh HrecT Hunrec] as Hh
      · iframe Hh HrecT Hunrec
        isplitr
        · unfold txnOwn
          isplitl
          · iexact Hsl
          · ipureintro; exact ⟨rfl, rfl⟩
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
        · iright; iexact Hnc
        simp only [↓reduceIte]
        ileft
        unfold knownEvB
        iexists es0 ++ [Ev.read tok τb], τb
        iframe Hdur0
        ipureintro
        refine ⟨⟨es0, ?_, by simp⟩, Hretp.2⟩
        simp [runTxnA, HB]
      try wp_auto
      wp_apply wp_Close tc cn false d.Server' la rra (fun _ => iprop(True)) $$ [] as %cerr -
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
      iframe Hhc
      unfold histView isHist
      iexact Hh
    · wp_apply wp_Intn (W64 2) as %j %Hj
      · (try iframe Hr); ipureintro; decide
      try wp_auto
      generalize decide (j = W64 0) = cc
      cases cc
      · try wp_auto
        imod tok_noCommit tok $$ Hund with #Hnc
        ihave He : encOwn e_ptr [] $$ [e]
        · unfold encOwn
          iexists _
          iframe
          isplitl
          · iapply ownSlice_nil
          · iapply ownSliceCap_nil
        wp_apply wp_ebyte1 $$ [$He] as He
        wp_apply wp_ebool1 $$ [$He] as He
        unfold encOwn
        icases He with ⟨%esl3, He, Hesl3, Hcap3⟩
        try wp_auto
        wp_apply wp_roundTrip _ k (.begin true :: ops.map .op) ans (.fin false) esl3 (DFrac.own 1)
            (reqsOk_sess_fin Hops) $$ [Hconv Hesl3] as %av %ok3 ⟨Hesl3, Hres⟩
        · iframe Hconv
          rw [show encReq (.fin false) = [] ++ encByte (W8 5) ++ encBool false from rfl]
          iframe Hesl3
          unfold commitAsked
          iintro %t0 %Ht0
          obtain ⟨hw, hc, rfl⟩ := commitTxn_fin Ht0
          cases hc
        rcases av with ⟨ab, aok⟩
        icases Hres with (⟨⟨%h1, %h2⟩, ⟨%xa, Hc, Hb, #Hok⟩⟩ | ⟨⟨%h1, %h2⟩, Hb, -⟩)
        rotate_left 1
        · -- no answer to the end
          try simp only at h2
          subst h1 h2
          try wp_auto
          ihave Hdec : decOwn a_ptr (DFrac.own 1) [] false $$ [Hda Hb]
          · unfold decOwn; iexists ab; iframe
          wp_apply wp_dbyte1 $$ [$Hdec] as %x0 ⟨%rest1, %ok1, Hdec, %Hx0⟩
          obtain ⟨rfl, rfl, rfl⟩ := Hx0
          unfold decOwn
          icases Hdec with ⟨%dsl3, Hda3, Hdsl3⟩
          try wp_auto
          wp_apply wp_now h ρ q.half ((ρ, call.toNat) : Clk) $$ [Hw] as %ret ⟨Hh, -, %Hretp⟩
          · iframe Hcall
            unfold histView isHist
            iexists γr'
            iframe Hw Hround' Hmu' Hinv' Hclk'
            ipureintro; exact Hrb'
          try wp_auto
          iapply fupd_wp
          imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
          imodintro
          wp_apply wp_add h ρ q.half q.half _ _ call (W64 9223372036854775807)
              (Rec.mk tok ⟨true, ops, false⟩ call.toNat ⟨false, []⟩ neverN) $$ [Hh HrecT Hunrec] as Hh
          · iframe Hh HrecT Hunrec
            isplitr
            · unfold txnOwn
              isplitl
              · iexact Hsl
              · ipureintro; exact ⟨rfl, rfl⟩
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
            · iright; iexact Hnc
            simp only [Bool.false_eq_true, ↓reduceIte]
            first | itrivial | (ipureintro; first | rfl | trivial)
          try wp_auto
          wp_apply wp_Close tc cn false d.Server' la rra (fun _ => iprop(True)) $$ [] as %cerr -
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
          iframe Hhc
          unfold histView isHist
          iexact Hh
        try simp only at h2
        subst h1 h2
        ihave ⟨Hconv, %r1, %Hr1, #Hfor1⟩ := convC_ans _ k _ _ (Req.begin true :: ops.map .op).length xa
          (by simp) $$ [$Hc $Hok]
        simp only [List.getElem?_concat_length, Option.some.injEq] at Hr1
        subst Hr1
        rcases xa with ⟨code, res⟩ | cd | y
        rotate_left 1
        all_goals try (simp only [ansFor]; iexfalso; iexact Hfor1)
        simp only [ansFor]
        try wp_auto
        ihave Hdec : decOwn a_ptr (DFrac.own 1) (encAns (.code cd)) true $$ [Hda Hb]
        · unfold decOwn; iexists ab; iframe
        wp_apply wp_dbyte1 $$ [$Hdec] as %x0 ⟨%rest1, %ok1, Hdec, %Hx0⟩
        simp only [encAns, encByte] at Hx0
        obtain ⟨hx0e, rfl, rfl⟩ := Hx0
        subst x0
        unfold decOwn
        icases Hdec with ⟨%dsl3, Hda3, Hdsl3⟩
        try wp_auto
        wp_apply wp_now h ρ q.half τb $$ [Hw] as %ret ⟨Hh, -, %Hretp⟩
        · iframe Hτb
          unfold histView isHist
          iexists γr'
          iframe Hw Hround' Hmu' Hinv' Hclk'
          ipureintro; exact Hrb'
        try wp_auto
        have hret := sint_eq_toNat ret (by omega)
        iapply fupd_wp
        imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
        imod ownSlice_persist _ _ _ $$ Hxs with #Hxs
        imod resOwns_persist _ _ $$ Hras with #Hras
        imodintro
        wp_apply wp_add h ρ q.half q.half _ _ call ret
            (Rec.mk tok ⟨true, ops, false⟩ call.toNat ⟨true, (runOpsA B true ops).2⟩ ret.toNat) $$ [Hh HrecT Hunrec] as Hh
        · iframe Hh HrecT Hunrec
          isplitr
          · unfold txnOwn
            isplitl
            · iexact Hsl
            · ipureintro; exact ⟨rfl, rfl⟩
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
          · iright; iexact Hnc
          simp only [↓reduceIte]
          ileft
          unfold knownEvB
          iexists es0 ++ [Ev.read tok τb], τb
          iframe Hdur0
          ipureintro
          refine ⟨⟨es0, ?_, by simp⟩, Hretp.2⟩
          simp [runTxnA, HB]
        try wp_auto
        wp_apply wp_Close tc cn false d.Server' la rra (fun _ => iprop(True)) $$ [] as %cerr -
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
        iframe Hhc
        unfold histView isHist
        iexact Hh
      · try wp_auto
        imod tok_askCommit tok ⟨true, ops, true⟩ _ (txnKeepsFits_of_opOk _ Hops) $$ [$Hund $Htc] with #Hac
        ihave He : encOwn e_ptr [] $$ [e]
        · unfold encOwn
          iexists _
          iframe
          isplitl
          · iapply ownSlice_nil
          · iapply ownSliceCap_nil
        wp_apply wp_ebyte1 $$ [$He] as He
        wp_apply wp_ebool1 $$ [$He] as He
        unfold encOwn
        icases He with ⟨%esl3, He, Hesl3, Hcap3⟩
        try wp_auto
        wp_apply wp_roundTrip _ k (.begin true :: ops.map .op) ans (.fin true) esl3 (DFrac.own 1)
            (reqsOk_sess_fin Hops) $$ [Hconv Hesl3] as %av %ok3 ⟨Hesl3, Hres⟩
        · iframe Hconv
          rw [show encReq (.fin true) = [] ++ encByte (W8 5) ++ encBool true from rfl]
          iframe Hesl3
          unfold commitAsked
          iintro %t0 %Ht0
          obtain ⟨hw, hc, rfl⟩ := commitTxn_fin Ht0
          rw [Hk]; iexact Hac
        rcases av with ⟨ab, aok⟩
        icases Hres with (⟨⟨%h1, %h2⟩, ⟨%xa, Hc, Hb, #Hok⟩⟩ | ⟨⟨%h1, %h2⟩, Hb, -⟩)
        rotate_left 1
        · -- no answer to the end
          try simp only at h2
          subst h1 h2
          try wp_auto
          ihave Hdec : decOwn a_ptr (DFrac.own 1) [] false $$ [Hda Hb]
          · unfold decOwn; iexists ab; iframe
          wp_apply wp_dbyte1 $$ [$Hdec] as %x0 ⟨%rest1, %ok1, Hdec, %Hx0⟩
          obtain ⟨rfl, rfl, rfl⟩ := Hx0
          unfold decOwn
          icases Hdec with ⟨%dsl3, Hda3, Hdsl3⟩
          try wp_auto
          wp_apply wp_now h ρ q.half ((ρ, call.toNat) : Clk) $$ [Hw] as %ret ⟨Hh, -, %Hretp⟩
          · iframe Hcall
            unfold histView isHist
            iexists γr'
            iframe Hw Hround' Hmu' Hinv' Hclk'
            ipureintro; exact Hrb'
          try wp_auto
          iapply fupd_wp
          imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
          imodintro
          wp_apply wp_add h ρ q.half q.half _ _ call (W64 9223372036854775807)
              (Rec.mk tok ⟨true, ops, true⟩ call.toNat ⟨false, []⟩ neverN) $$ [Hh HrecT Hunrec] as Hh
          · iframe Hh HrecT Hunrec
            isplitr
            · unfold txnOwn
              isplitl
              · iexact Hsl
              · ipureintro; exact ⟨rfl, rfl⟩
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
            · ileft
              isplitr
              · ipureintro; exact ⟨rfl, rfl⟩
              iexact Hac
            simp only [Bool.false_eq_true, ↓reduceIte]
            first | itrivial | (ipureintro; first | rfl | trivial)
          try wp_auto
          wp_apply wp_Close tc cn false d.Server' la rra (fun _ => iprop(True)) $$ [] as %cerr -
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
          iframe Hhc
          unfold histView isHist
          iexact Hh
        try simp only at h2
        subst h1 h2
        ihave ⟨Hconv, %r1, %Hr1, #Hfor1⟩ := convC_ans _ k _ _ (Req.begin true :: ops.map .op).length xa
          (by simp) $$ [$Hc $Hok]
        simp only [List.getElem?_concat_length, Option.some.injEq] at Hr1
        subst Hr1
        rcases xa with ⟨code, res⟩ | cd | y
        rotate_left 1
        all_goals try (simp only [ansFor]; iexfalso; iexact Hfor1)
        simp only [ansFor]
        try wp_auto
        ihave Hdec : decOwn a_ptr (DFrac.own 1) (encAns (.code cd)) true $$ [Hda Hb]
        · unfold decOwn; iexists ab; iframe
        wp_apply wp_dbyte1 $$ [$Hdec] as %x0 ⟨%rest1, %ok1, Hdec, %Hx0⟩
        simp only [encAns, encByte] at Hx0
        obtain ⟨hx0e, rfl, rfl⟩ := Hx0
        subst x0
        unfold decOwn
        icases Hdec with ⟨%dsl3, Hda3, Hdsl3⟩
        try wp_auto
        by_cases hcd : cd = cOK
        · ihave ⟨%Bf, %esf, %τf, #Hbf, #Hdurf, #Hτf, %HBf⟩ := Hfor1 $$ []
          · ipureintro; refine ⟨?_, ?_, hcd⟩ <;> simp [sessW]
          rw [List.take_left' (by simp), sessOps_begin, sessOps_ops]
          unfold baseIs
          ihave %HBB := mono_list_idx_agree (GF := GF) k.base 0 B Bf $$ Hbase Hbf
          subst HBB
          wp_apply wp_now h ρ q.half τf $$ [Hw] as %ret ⟨Hh, -, %Hretp⟩
          · iframe Hτf
            unfold histView isHist
            iexists γr'
            iframe Hw Hround' Hmu' Hinv' Hclk'
            ipureintro; exact Hrb'
          try wp_auto
          have hret := sint_eq_toNat ret (by omega)
          wp_if_destruct
          all_goals first
            | (exfalso; simp_all [cOK]; done)
            | skip
          iapply fupd_wp
          imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
          imod ownSlice_persist _ _ _ $$ Hxs with #Hxs
          imod resOwns_persist _ _ $$ Hras with #Hras
          imodintro
          wp_apply wp_add h ρ q.half q.half _ _ call ret
              (Rec.mk tok ⟨true, ops, true⟩ call.toNat ⟨true, (runOpsA B true ops).2⟩ ret.toNat) $$ [Hh HrecT Hunrec] as Hh
          · iframe Hh HrecT Hunrec
            isplitr
            · unfold txnOwn
              isplitl
              · iexact Hsl
              · ipureintro; exact ⟨rfl, rfl⟩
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
            · ileft
              isplitr
              · ipureintro; exact ⟨rfl, rfl⟩
              iexact Hac
            simp only [↓reduceIte]
            ileft
            unfold knownEvB
            simp only [Hk]
            iexists esf ++ [Ev.commit tok ⟨true, ops, true⟩ τf], τf
            iframe Hdurf
            ipureintro
            refine ⟨⟨esf, ?_, by simp⟩, Hretp.2⟩
            simp [runTxnA, HBf]
          try wp_auto
          wp_apply wp_Close tc cn false d.Server' la rra (fun _ => iprop(True)) $$ [] as %cerr -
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
          iframe Hhc
          unfold histView isHist
          iexact Hh
        · wp_apply wp_now h ρ q.half ((ρ, call.toNat) : Clk) $$ [Hw] as %ret ⟨Hh, -, %Hretp⟩
          · iframe Hcall
            unfold histView isHist
            iexists γr'
            iframe Hw Hround' Hmu' Hinv' Hclk'
            ipureintro; exact Hrb'
          try wp_auto
          have hret := sint_eq_toNat ret (by omega)
          wp_if_destruct
          all_goals first | (exfalso; exact hcd rfl) | skip
          iapply fupd_wp
          imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
          imodintro
          wp_apply wp_add h ρ q.half q.half _ _ call (W64 9223372036854775807)
              (Rec.mk tok ⟨true, ops, true⟩ call.toNat ⟨false, []⟩ neverN) $$ [Hh HrecT Hunrec] as Hh
          · iframe Hh HrecT Hunrec
            isplitr
            · unfold txnOwn
              isplitl
              · iexact Hsl
              · ipureintro; exact ⟨rfl, rfl⟩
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
            · ileft
              isplitr
              · ipureintro; exact ⟨rfl, rfl⟩
              iexact Hac
            simp only [Bool.false_eq_true, ↓reduceIte]
            first | itrivial | (ipureintro; first | rfl | trivial)
          try wp_auto
          wp_apply wp_Close tc cn false d.Server' la rra (fun _ => iprop(True)) $$ [] as %cerr -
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
          iframe Hhc
          unfold histView isHist
          iexact Hh

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
