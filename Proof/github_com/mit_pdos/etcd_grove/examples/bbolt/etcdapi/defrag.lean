/-
Lean-first (no Rocq counterpart).

The proof of `defrag`: the connection dialed and its close deferred; the request encoded; the call read
(`history.now`, after some reading of the clock, `clk_lb_any`); a view's token issued (`tok_issue_view_avoid`),
never asking to commit, the connection registered (`conv_register`); `roundTrip`, the answer's code
decoded (`dec.byte1`); the return read, after the call; the record: known (a read-only transaction with no
operation, called before it returned) on a success, else unknown at `never`; the close.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.defrag
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dial
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.history__now
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.history__add
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.roundTrip
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__byte1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__u64
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__byte1
public import Perennial.Spec.math.rand.Intn
public import Net.Spec.net.Conn__Close
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas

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

theorem defrag.wp_proof (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG))
    (wp_dial : dial.spec (GF := GF) (hG := hG))
    (wp_now : history.now.spec (GF := GF) (hG := hG))
    (wp_roundTrip : roundTrip.spec (GF := GF) (hG := hG))
    (wp_add : history.add.spec (GF := GF) (hG := hG))
    (wp_ebyte1 : enc.byte1.spec (GF := GF) (hG := hG))
    (wp_eu64 : enc.u64.spec (GF := GF) (hG := hG))
    (wp_dbyte1 : dec.byte1.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG)) :
    defrag.spec (GF := GF) (hG := hG) := by
  intro d h ρ q
  wp_start as ⟨#Ha, Hh⟩
  ihave #Hr : (isPkgInit (PROP := IProp GF) pkg_id.math.rand) $$ []
  · iPkgInit
  ihave #Hslots : depSlotsCtx (Gg := hG.goose_globalGS) $$ []
  · ihave #Ha2 := Ha
    unfold etcdapiAddr
    icases Ha2 with ⟨-, #H⟩
    iexact H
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
  icases Hc0 with ⟨%t, %la, %ra, %Hct, #Hca⟩
  subst Hct
  try wp_auto
  ihave He : encOwn e_ptr [] $$ [e]
  · unfold encOwn
    iexists _
    iframe
    isplitl
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply wp_ebyte1 $$ [$He] as He
  wp_apply +noauto wp_Intn (W64 5) as %l %Hl
  · (try iframe Hr); ipureintro; decide
  wp_auto_lc 2
  wp_apply wp_eu64 $$ [$He] as He
  try wp_auto
  unfold histOwn
  icases Hh with ⟨Hh, Hhc⟩
  unfold histView
  icases Hh with ⟨%γr, #Hi, Hw⟩
  unfold isHist
  icases Hi with ⟨%Hrb, #Hround, #Hmu, #Hinv, #Hclk⟩
  iapply fupd_wp
  imod clk_lb_any $$ [$Hlc1 $Hclk] with ⟨%τ0, #Hτ0⟩
  imodintro
  wp_apply wp_now h ρ q τ0 $$ [Hw] as %call ⟨Hh, #Hcall, %Hcallp⟩
  · iframe Hτ0
    unfold histView isHist
    iexists γr
    iframe Hw Hround Hmu Hinv Hclk
    ipureintro; exact Hrb
  unfold histView isHist
  icases Hh with ⟨%γr', ⟨%Hrb', #Hround', #Hmu', #Hinv', #Hclk'⟩, Hw⟩
  ihave Hd : dialed (GF := GF) (interface.mkOk (go.PointerType net.TCPConn.ty) #t) d.Server' $$ [Hend Hfresh Hrdl]
  · unfold dialed
    iexists cn
    iframe Hconn Hend Hfresh Hrdl
  iapply fupd_wp
  imod tok_issue_view_avoid [] ⊤ (fun _ _ => CoPset.mem_full) ρ h γr' q ((ρ, call.toNat) : Clk) rfl
    $$ [$Hlc2 $Hinv' $Hround' $Hw $Hcall] with ⟨%tok, -, Hw, Hf⟩
  unfold tokFreshV
  icases Hf with ⟨-, #Htc, HlpR, HlpC, #Hnc, HrecT, Hunrec⟩
  imod conv_register ⊤ (fun _ _ => CoPset.mem_full) _ d.Server' tok ((ρ, call.toNat) : Clk)
    $$ [$Hslots $Hd $HlpR $HlpC $Htc] with ⟨%k, %Hk, Hconv⟩
  imodintro
  try wp_auto
  unfold encOwn
  icases He with ⟨%esl, He, Hesl, Hcap⟩
  try wp_auto
  wp_apply wp_roundTrip _ k [] [] (Req.defrag l) esl (DFrac.own 1) (by simp [reqsOk]) $$ [Hconv Hesl]
    as %av %ok ⟨Hesl, Hres⟩
  · iframe Hconv
    rw [show encReq (Req.defrag l) = [] ++ encByte (W8 6) ++ encU64 l from rfl]
    iframe Hesl
    unfold commitAsked
    iintro %t0 %Ht0
    simp [commitTxn] at Ht0
  rcases av with ⟨ab, aok⟩
  ihave ⟨%bs, Hb, %Hokeq⟩ : (∃ bs, ab ↦* bs ∗ ⌜aok = ok⌝ : IProp GF) $$ [Hres]
  · icases Hres with (⟨⟨%h1, %h2⟩, ⟨%x, -, Hb, -⟩⟩ | ⟨⟨%h1, %h2⟩, Hb, -⟩)
    · iexists _; iframe Hb; ipureintro; simp only at h2; rw [h1, h2]
    · iexists _; iframe Hb; ipureintro; simp only at h2; rw [h1, h2]
  subst Hokeq
  try wp_auto
  ihave Hdec : decOwn a_ptr (DFrac.own 1) bs aok $$ [a Hb]
  · unfold decOwn; iexists ab; iframe
  wp_apply wp_dbyte1 $$ [$Hdec] as %x0 ⟨%rest', %ok', Hdec, %Hx0⟩
  try wp_auto
  wp_apply wp_now h ρ q.half ((ρ, call.toNat) : Clk) $$ [Hw] as %ret ⟨Hh, -, %Hretp⟩
  · iframe Hcall
    unfold histView isHist
    iexists γr'
    iframe Hw Hround' Hmu' Hinv' Hclk'
    ipureintro; exact Hrb'
  unfold decOwn
  icases Hdec with ⟨%sl2, Ha2, Hsl2⟩
  try wp_auto
  have hcall := sint_eq_toNat call (by omega)
  have hlt : call.toNat < ret.toNat := by
    have := Hretp.2; unfold clkLt at this; omega
  cases aok <;> cases ok' <;> try wp_auto
  rotate_left 3
  wp_if_destruct
  all_goals first
  | (
    wp_apply wp_add h ρ q.half q.half _ _ call (W64 9223372036854775807)
        (Rec.mk tok ⟨false, [], false⟩ call.toNat ⟨false, []⟩ neverN) $$ [Hh HrecT Hunrec] as Hh
    · iframe Hh HrecT Hunrec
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
    wp_apply wp_Close t cn false d.Server' la ra (fun _ => iprop(True)) $$ [] as %cerr -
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
    iexact Hh)
  | (
    wp_apply wp_add h ρ q.half q.half _ _ call ret
        (Rec.mk tok ⟨false, [], false⟩ call.toNat ⟨true, []⟩ ret.toNat) $$ [Hh HrecT Hunrec] as Hh
    · iframe Hh HrecT Hunrec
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
      · ipureintro; exact ⟨hcall, sint_eq_toNat ret (by omega)⟩
      unfold recOk recOut
      isplitr
      · ileft; iexact Htc
      isplitr
      · iright; iexact Hnc
      simp only [↓reduceIte]
      iright
      ipureintro
      exact ⟨trivial, trivial, trivial, hlt⟩
    try wp_auto
    wp_apply wp_Close t cn false d.Server' la ra (fun _ => iprop(True)) $$ [] as %cerr -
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
    iexact Hh)


end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
