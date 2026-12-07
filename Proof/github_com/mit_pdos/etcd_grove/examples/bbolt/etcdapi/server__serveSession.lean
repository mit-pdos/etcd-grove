/-
Lean-first (no Rocq counterpart).

The proof of `server.serveSession` (W3d): a loop whose invariant holds the session's transaction (its
data the session's operations so far, run from the base `B`), the requests read (`Begin(w)` and the
operations, a lower bound of the checker's list) and the server end's bytes, in one of two states:
**healthy**, the answers written whole, one per request, their authority in hand; or **broken**, after a
`send` that wrote a strict prefix `wp` of one more answer's frame. A frame read whole (`recv`) is, by
`reqP` (its slot the conversation's, `reqP_sent_le_whole`; its requests comparable with those read), the
next request (`frames_parse`): an operation `opOk w` or the session's end (`sessOk_next`). In the broken
state no further request can be read: `reqP` allows request `i+1` only once the server end has written
`i` answers whole (`reqP_sent_le`), a contradiction. An operation is run (`runOp`) and answered with its
result (`ansFor`'s `op` row, `runOpsA_snoc_last`), its authority raised before the `send`
(`ans_snoc`); the end commits (a writable session, if asked: `end` over the commit LP with the session's
`askedCommit`, `commitTxn_sess`) or rolls back, and is answered. A failed `recv` rolls back.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__serveSession
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.recv
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.send
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__runOp
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.end_
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.rollback
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__byte1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__op
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__bool1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__result
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__byte1
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ServeLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem server.serveSession.wp_proof
    (wp_recv : recv.spec (GF := GF) (hG := hG))
    (wp_send : send.spec (GF := GF) (hG := hG))
    (wp_runOp : server.runOp.spec (GF := GF) (hG := hG))
    (wp_end : «end».spec (GF := GF) (hG := hG))
    (wp_rollback : rollback.spec (GF := GF) (hG := hG))
    (wp_dbyte1 : dec.byte1.spec (GF := GF) (hG := hG))
    (wp_dop : dec.op.spec (GF := GF) (hG := hG))
    (wp_dbool1 : dec.bool1.spec (GF := GF) (hG := hG))
    (wp_eresult : enc.result.spec (GF := GF) (hG := hG))
    (wp_ebyte1 : enc.byte1.spec (GF := GF) (hG := hG)) :
    server.serveSession.spec (GF := GF) (hG := hG) := by
  intro _ _ _ _ _ s tx w c g sn cfg q k B h3 hfs hvB
  wp_start as ⟨Hs, #Hsnap, Htx, #Hbase, Hconv, Hw, Htt⟩
  unfold convS
  icases Hconv with ⟨%cn, %a, %γs, %rb, #Hconn, #Haddr, #Hof, #Hrlb, Hauth, #Hoks, Hend, Hrdl⟩
  unfold connEnd
  icases Hend with ⟨Hsend, Hrecv⟩
  unfold srvShare
  icases Hs with ⟨%db, Hdb, #Hbolt, #Hgen, Hcell, Hkey, %Rk, %dirk, %jk, %γss, #Hsa⟩
  ihave #Hgen' := Hgen
  unfold srvGenCtx
  icases Hgen' with ⟨-, -, -, %hγ, -, -⟩
  icases (threadTokFrom_succ 2 (by omega)).1 $$ Htt with ⟨H2, H3⟩
  try wp_auto
  ihave HI : (∃ (ops : List EOp) (A : List Ans) (wp : List w8) (T : bbolt.TxView) (b : Bool),
      "Htx" ∷ bbolt.boltTx tx cfg.γ 1 T ∗
      "%HT" ∷ ⌜T.rw = w ∧ T.base = B ∧ T.cur = (runOpsA B w ops).1 ∧
          (w = false → T = bbolt.TxView.ro T.cur) ∧ valsNE T.cur⌝ ∗
      "#Hrl" ∷ monoListLbOwn k.reqs (Req.begin w :: ops.map Req.op) ∗
      "Hsend" ∷ sendTok (Gg := hG.goose_globalGS) cn true ansP (frames (A.map encAns) ++ wp) ∗
      "Hrecv" ∷ recvTok (Gg := hG.goose_globalGS) cn true reqP
        (frames ((Req.begin w :: ops.map Req.op).map encReq)) ∗
      "Hrdl" ∷ rdlTok (Gg := hG.goose_globalGS) cn true b ∗
      "%HA" ∷ ⌜∀ y ∈ A, (encAns y).length < 2 ^ 63⌝ ∗
      "Hst" ∷ ((⌜wp = [] ∧ A.length = ops.length + 1⌝ ∗ monoListAuthOwn k.anss 1 A ∗
          [∗list] i ↦ y ∈ A, ansOk (GF := GF) k i y) ∨
        (∃ x, ⌜wp <+: frame (encAns x) ∧ wp.length < (frame (encAns x)).length ∧
          (encAns x).length < 2 ^ 63 ∧ A.length = ops.length⌝)) : IProp GF)
      $$ [Htx Hsend Hrecv Hrdl Hauth]
  · iexists [], [Ans.code cOK], [], _, rb
    rw [List.append_nil]
    simp only [List.map_nil]
    iframe Htx Hsend Hrecv Hrdl Hrlb
    isplitr
    · ipureintro
      refine ⟨by cases w <;> rfl, by cases w <;> rfl, by cases w <;> rfl, fun h => by subst h; rfl, ?_⟩
      cases w <;> exact hvB
    isplitr
    · ipureintro
      intro y hy
      rw [List.mem_singleton.1 hy]
      decide
    ileft
    iframe Hauth Hoks
    ipureintro; simp
  wp_for HI
  ihave HrL := recvTok_L (Gg := hG.goose_globalGS) cn true _ _ $$ Hrecv
  wp_apply wp_recv c cn true a reqP _ b $$ [HrL Hrdl] as %dv %okR ⟨%got, %rb', HrL, Hrdl, %Hdv, Hres⟩
  · iframe Hconn HrL Hrdl
  rcases dv with ⟨dsl, dok⟩
  icases Hres with (⟨%Hf, Hnil⟩ | ⟨%bd, ⟨%Hokt, %Hgot, %Hbd⟩, Hbd⟩)
  · subst Hf
    try wp_auto
    wp_apply wp_rollback tx cfg.γ T $$ [Htx] as ⟨-, Hlv⟩
    · iframe Htx
    try wp_auto
    wp_for_post
    iapply HΦ
    isplitl [Hdb Hcell Hkey]
    · iexists db
      iframe Hdb Hbolt Hgen Hcell Hkey
      iexists Rk, dirk, jk, γss; iexact Hsa
    isplitl [Hw Hlv H2 H3]
    · iapply serve_levels k.tok w T.rw cfg.γ.lvl HT.1 hγ.2 h3
      iframe Hw Hlv H2 H3
    iexists cn, a
    iexact Hconn
  subst Hokt Hgot
  wp_auto_lc 1
  simp only at Hdv
  subst Hdv
  ihave HrT := recvTokL_later (Gg := hG.goose_globalGS) cn true _ _ $$ HrL
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HrT with HrT
  icases recvTok_proto (Gg := hG.goose_globalGS) cn true _ _ $$ HrT with ⟨HrT, #Hpp⟩
  unfold protoPrefix
  icases Hpp with (%Hnil | ⟨%ext, %Hext, #HP⟩)
  · exfalso
    have := congrArg List.length Hnil
    simp [frame_length'] at this
  have hbd63 : bd.length < 2 ^ 63 := by have h26 : bd.length ≤ 2 ^ 26 := Hbd; omega
  icases Hst with (⟨⟨%Hwp, %HAl⟩, Hauth, #HoksA⟩ | ⟨%x, %Hbr⟩)
  rotate_left 1
  · -- broken: no further request can have been written
    icases reqP_sent_le cn γs k A x wp ext HA Hbr.2.2.1 Hbr.1 Hbr.2.1 $$ Hof Hsend HP with
      ⟨Hsend, %rs', #Hlb', #Hask', %Hr'⟩
    icases mono_list_lb_valid k.reqs _ rs' $$ Hrl Hlb' with %Hcmp
    obtain ⟨Hext', -, Hle, Hb'⟩ := Hr'
    subst Hext'
    obtain ⟨y, -, -, hpre⟩ := frames_parse encReq Hcmp hbd63 Hb' Hext
    exfalso
    have := hpre.length_le
    simp only [List.length_append, List.length_cons, List.length_map, List.length_singleton] at this
    omega
  subst Hwp
  isimp only [List.append_nil] at Hsend
  icases reqP_sent_le_whole cn γs k A ext HA $$ Hof Hsend HP with ⟨Hsend, %rs', #Hlb', #Hask', %Hr'⟩
  obtain ⟨Hext', Hok', Hb'⟩ := Hr'
  icases mono_list_lb_valid k.reqs _ rs' $$ Hrl Hlb' with %Hcmp
  subst Hext'
  obtain ⟨y, hy, hbdy, more, hmore⟩ := frames_parse encReq Hcmp hbd63 Hb' Hext
  subst hbdy hmore
  have hs : sessOk w (ops.map Req.op ++ y :: more) := by
    simp only [List.cons_append, List.append_assoc, List.singleton_append] at Hok'
    exact (reqsOk_begin w _).1 Hok'
  ihave Hdec : decOwn d_ptr (DFrac.own 1) (encReq y) true $$ [d Hbd]
  · unfold decOwn; iexists dsl; iframe
  wp_apply wp_dbyte1 $$ [$Hdec] as %x0 ⟨%rest1, %ok1, Hdec, %Hx0⟩
  rcases sessOk_next w ops y more hs with ⟨o, rfl, hoo⟩ | ⟨cf, rfl, rfl⟩
  · simp only [encReq, encByte, List.singleton_append] at Hx0
    obtain ⟨rfl, rfl, rfl⟩ := Hx0
    try wp_auto
    wp_apply wp_dop $$ [$Hdec] as %x1 ⟨%rest2, %ok2, Hdec, %Hx1⟩
    obtain ⟨hxo, hr2, hok2⟩ := Hx1.2.2 o [] (List.append_nil _).symm
    subst x1 rest2 ok2
    unfold decOwn
    icases Hdec with ⟨%dsl2, Hd, Hdsl2⟩
    try wp_auto
    wp_apply wp_runOp s tx cfg.γ 1 T w o sn q.half hoo hoo.2.2.2.2.2 HT.1 (fun _ => rfl) HT.2.2.2.1 HT.2.2.2.2
        $$ [$Hsnap $Htx $H2 Hkey] as %r ⟨H2, Hrd, %T', %rA, Htx, Hr, %hT'⟩
    · unfold srvRd; iexists Rk, dirk, jk, γss; iframe Hsa Hkey
    iunfold srvRd at Hrd
    icases Hrd with ⟨%R', %d', %j', %γ', -, Hkey⟩
    obtain ⟨hrw', hbase', hcur', hro', hv', hrA⟩ := hT'
    ihave He : encOwn e_ptr [] $$ [e]
    · unfold encOwn
      iexists _
      iframe
      isplitl
      · iapply ownSlice_nil
      · iapply ownSliceCap_nil
    wp_apply wp_eresult $$ [$He $Hr] as ⟨He, -⟩
    unfold encOwn
    icases He with ⟨%esl, He, Hesl, Hcap⟩
    ihave Hesl : esl ↦* encAns (Ans.res rA) $$ [Hesl]
    · rw [show encAns (Ans.res rA) = [] ++ encResult rA from rfl]
      iexact Hesl
    ihave %Hbl := ownSlice_len $$ Hesl
    have hx63 : (encAns (Ans.res rA)).length < 2 ^ 63 := by
      rw [Hbl.1]; have := Hbl.2; word
    have hi : (Req.begin w :: ops.map Req.op ++ [Req.op o])[A.length]? = some (Req.op o) := by
      rw [HAl]; simp
    ihave #Hlbo : monoListLbOwn k.reqs (Req.begin w :: ops.map Req.op ++ [Req.op o]) $$ []
    · iapply monoListLbOwn_le _ (List.prefix_append _ _) $$ Hlb'
    ihave #Hfor : (□ ansFor (GF := GF) k (Req.begin w :: ops.map Req.op ++ [Req.op o]) A.length
        (Req.op o) (Ans.res rA)) $$ []
    · imodintro
      simp only [ansFor]
      iintro %hne
      iexists w, B
      iframe Hbase
      ipureintro
      refine ⟨rfl, ?_⟩
      have hrA' : rA = (applyA T.cur w o).2 := hrA.resolve_right (fun h => hne h.2)
      rw [HAl, List.take_of_length_le (by simp), sessOps_sess,
        show sessOps [Req.op o] = [o] from rfl, runOpsA_snoc_last, ← HT.2.2.1, hrA']
    imod ans_snoc cn γs k A (Ans.res rA) _ (Req.op o) HA hx63 hi $$ Hof Hauth HoksA Hlbo Hfor with
      ⟨Hauth, #HoksA', #HPa⟩
    try wp_auto
    wp_apply wp_send c cn true a ansP (frames (A.map encAns)) esl (encAns (Ans.res rA)) (DFrac.own 1)
      $$ [$Hconn $Hesl $Hsend $HPa] as %okS ⟨%wr, -, Hsend, %Hwr⟩
    try wp_auto
    wp_for_post
    have hR : frames ((Req.begin w :: (ops ++ [o]).map Req.op).map encReq) =
        frames ((Req.begin w :: ops.map Req.op).map encReq) ++ frame (encReq (Req.op o)) := by
      rw [← frames_snoc]; simp
    have hL : Req.begin w :: (ops ++ [o]).map Req.op = Req.begin w :: ops.map Req.op ++ [Req.op o] := by
      simp
    have hT' : T'.rw = w ∧ T'.base = B ∧ T'.cur = (runOpsA B w (ops ++ [o])).1 ∧
        (w = false → T' = bbolt.TxView.ro T'.cur) ∧ valsNE T'.cur := by
      refine ⟨hrw', hbase'.trans HT.2.1, ?_, fun hw => ?_, hv'⟩
      · rw [hcur', HT.2.2.1, runOpsA_snoc]
      · rw [hro' hw]; exact HT.2.2.2.1 hw
    by_cases hfull : wr = frame (encAns (Ans.res rA))
    · subst hfull
      iframe
      iexists ops ++ [o], A ++ [Ans.res rA], [], T', rb'
      rw [hR, hL, show frames ((A ++ [Ans.res rA]).map encAns) ++ [] =
        frames (A.map encAns) ++ frame (encAns (Ans.res rA)) by
          rw [List.append_nil, List.map_append, List.map_singleton, frames_snoc]]
      iframe Htx Hlbo Hsend HrT Hrdl
      isplitr
      · ipureintro; exact hT'
      isplitr
      · ipureintro
        intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact HA y hy
        · rw [List.mem_singleton.1 hy]; exact hx63
      ileft
      iframe Hauth HoksA'
      ipureintro
      simp [HAl]
    · iframe
      iexists ops ++ [o], A, wr, T', rb'
      rw [hR, hL]
      iframe Htx Hlbo Hsend HrT Hrdl
      isplitr
      · ipureintro; exact hT'
      isplitr
      · ipureintro; exact HA
      iright
      iexists Ans.res rA
      ipureintro
      refine ⟨Hwr.1, Nat.lt_of_le_of_ne Hwr.1.length_le (fun h => hfull (Hwr.1.eq_of_length h)), hx63, ?_⟩
      simp [HAl]
  · simp only [encReq, encByte, List.singleton_append] at Hx0
    obtain ⟨rfl, rfl, rfl⟩ := Hx0
    try wp_auto
    wp_apply wp_dbool1 $$ [$Hdec] as %cm ⟨%rest3, %ok3, Hdec, %Hx3⟩
    simp only [encBool] at Hx3
    obtain ⟨hcm, hr3, hok3⟩ := Hx3
    have hcm' : cm = cf := by rw [hcm]; cases cf <;> decide
    subst hcm' hr3 hok3
    unfold decOwn
    icases Hdec with ⟨%dsl3, Hd, Hdsl3⟩
    ihave #Hlbf : monoListLbOwn k.reqs (Req.begin w :: ops.map Req.op ++ [Req.fin cm]) $$ []
    · iapply monoListLbOwn_le _ (List.prefix_append _ _) $$ Hlb'
    have hi : (Req.begin w :: ops.map Req.op ++ [Req.fin cm])[A.length]? = some (Req.fin cm) := by
      rw [HAl]; simp
    have htk : sessOps ((Req.begin w :: ops.map Req.op ++ [Req.fin cm]).take A.length) = ops := by
      rw [HAl, List.take_left' (by simp)]
      have := sessOps_sess w ops []
      rw [List.append_nil, show sessOps ([] : List Req) = [] from rfl, List.append_nil] at this
      exact this
    cases w <;> cases cm
    case true.true =>
      try wp_auto
      isimp only [↓reduceIte] at Hw
      icases Hw with ⟨HlpC, H1⟩
      wp_apply wp_end tx true g sn cfg q.half k.tok ⟨true, ops, true⟩ T $$ [Htx Hcell HlpC]
        as %code ⟨-, Hend⟩
      · iframe Htx
        isimp only [↓reduceIte]
        iframe Hcell HlpC
        isplitr
        · ipureintro
          refine ⟨HT.1, trivial, trivial, ?_, HT.2.2.2.2⟩
          rw [HT.2.2.1, HT.2.1]
          simp [runTxnA]
        isplitr
        · unfold srvGenCtx; iexact Hgen
        unfold commitAsked
        iapply Hask'
        ipureintro
        rw [List.append_nil]
        exact commitTxn_sess ops
      try isimp only [↓reduceIte] at Hend
      icases Hend with ⟨Hcell, %hcode, Hev⟩
      ihave H1 : threadTokFrom (GF := GF) 1 $$ [H1 H2 H3]
      · iapply (threadTokFrom_succ 1 (by omega)).2
        iframe H1
        iapply (threadTokFrom_succ 2 (by omega)).2
        iframe H2 H3
      ihave #Hfor : (□ ansFor (GF := GF) k (Req.begin true :: ops.map Req.op ++ [Req.fin true]) A.length
          (Req.fin true) (Ans.code code)) $$ [Hev]
      · by_cases hok : code = cOK
        · ispecialize Hev $$ %hok
          icases Hev with ⟨%es, %τ, #Hdur, #Hτ, %hes⟩
          imodintro
          simp only [ansFor]
          iintro %_
          iexists B, es, τ
          rw [htk]
          iframe Hbase Hdur Hτ
          ipureintro
          rw [hes, HT.2.1]
        · imodintro
          simp only [ansFor]
          iintro %h
          exact absurd h.2.2 hok
      ihave He : encOwn e_ptr [] $$ [e]
      · unfold encOwn
        iexists _
        iframe
        isplitl
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      wp_apply wp_ebyte1 $$ [$He] as He
      unfold encOwn
      icases He with ⟨%esl, He, Hesl, Hcap⟩
      ihave Hesl : esl ↦* encAns (Ans.code code) $$ [Hesl]
      · rw [show encAns (Ans.code code) = [] ++ encByte code from rfl]
        iexact Hesl
      have hx63 : (encAns (Ans.code code)).length < 2 ^ 63 := by simp [encAns, encByte]
      imod ans_snoc cn γs k A (Ans.code code) _ (Req.fin _) HA hx63 hi $$ Hof Hauth HoksA Hlbf Hfor with
        ⟨-, -, #HPa⟩
      try wp_auto
      wp_apply wp_send c cn true a ansP (frames (A.map encAns)) esl (encAns (Ans.code code)) (DFrac.own 1)
        $$ [$Hconn $Hesl $Hsend $HPa] as %okS -
      try wp_auto
      wp_for_post
      iapply HΦ
      isplitl [Hdb Hcell Hkey]
      · iexists db
        iframe Hdb Hbolt Hgen Hcell Hkey
        iexists Rk, dirk, jk, γss; iexact Hsa
      isplitl [H1]
      · iexact H1
      iexists cn, a
      iexact Hconn
    case false.false =>
      try wp_auto
      wp_apply wp_end tx false g sn cfg q.half k.tok ⟨false, ops, false⟩ T $$ [Htx] as %code ⟨-, Hend⟩
      · iframe Htx
        isimp only [Bool.false_eq_true, ↓reduceIte]
        iempintro
      try isimp only [Bool.false_eq_true, ↓reduceIte] at Hend
      icases Hend with ⟨%hcode, Hlv⟩
      ihave H1 : threadTokFrom (GF := GF) 1 $$ [Hw Hlv H2 H3]
      · iapply serve_levels k.tok false T.rw cfg.γ.lvl HT.1 hγ.2 h3
        iframe Hw Hlv H2 H3
      ihave #Hfor : (□ ansFor (GF := GF) k (Req.begin false :: ops.map Req.op ++ [Req.fin false]) A.length
          (Req.fin false) (Ans.code code)) $$ []
      · imodintro
        simp only [ansFor]
        iintro %h
        exfalso
        simp [sessW] at h
      ihave He : encOwn e_ptr [] $$ [e]
      · unfold encOwn
        iexists _
        iframe
        isplitl
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      wp_apply wp_ebyte1 $$ [$He] as He
      unfold encOwn
      icases He with ⟨%esl, He, Hesl, Hcap⟩
      ihave Hesl : esl ↦* encAns (Ans.code code) $$ [Hesl]
      · rw [show encAns (Ans.code code) = [] ++ encByte code from rfl]
        iexact Hesl
      have hx63 : (encAns (Ans.code code)).length < 2 ^ 63 := by simp [encAns, encByte]
      imod ans_snoc cn γs k A (Ans.code code) _ (Req.fin _) HA hx63 hi $$ Hof Hauth HoksA Hlbf Hfor with
        ⟨-, -, #HPa⟩
      try wp_auto
      wp_apply wp_send c cn true a ansP (frames (A.map encAns)) esl (encAns (Ans.code code)) (DFrac.own 1)
        $$ [$Hconn $Hesl $Hsend $HPa] as %okS -
      try wp_auto
      wp_for_post
      iapply HΦ
      isplitl [Hdb Hcell Hkey]
      · iexists db
        iframe Hdb Hbolt Hgen Hcell Hkey
        iexists Rk, dirk, jk, γss; iexact Hsa
      isplitl [H1]
      · iexact H1
      iexists cn, a
      iexact Hconn
    case false.true =>
      try wp_auto
      wp_apply wp_end tx false g sn cfg q.half k.tok ⟨false, ops, false⟩ T $$ [Htx] as %code ⟨-, Hend⟩
      · iframe Htx
        isimp only [Bool.false_eq_true, ↓reduceIte]
        iempintro
      try isimp only [Bool.false_eq_true, ↓reduceIte] at Hend
      icases Hend with ⟨%hcode, Hlv⟩
      ihave H1 : threadTokFrom (GF := GF) 1 $$ [Hw Hlv H2 H3]
      · iapply serve_levels k.tok false T.rw cfg.γ.lvl HT.1 hγ.2 h3
        iframe Hw Hlv H2 H3
      ihave #Hfor : (□ ansFor (GF := GF) k (Req.begin false :: ops.map Req.op ++ [Req.fin true]) A.length
          (Req.fin true) (Ans.code code)) $$ []
      · imodintro
        simp only [ansFor]
        iintro %h
        exfalso
        simp [sessW] at h
      ihave He : encOwn e_ptr [] $$ [e]
      · unfold encOwn
        iexists _
        iframe
        isplitl
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      wp_apply wp_ebyte1 $$ [$He] as He
      unfold encOwn
      icases He with ⟨%esl, He, Hesl, Hcap⟩
      ihave Hesl : esl ↦* encAns (Ans.code code) $$ [Hesl]
      · rw [show encAns (Ans.code code) = [] ++ encByte code from rfl]
        iexact Hesl
      have hx63 : (encAns (Ans.code code)).length < 2 ^ 63 := by simp [encAns, encByte]
      imod ans_snoc cn γs k A (Ans.code code) _ (Req.fin _) HA hx63 hi $$ Hof Hauth HoksA Hlbf Hfor with
        ⟨-, -, #HPa⟩
      try wp_auto
      wp_apply wp_send c cn true a ansP (frames (A.map encAns)) esl (encAns (Ans.code code)) (DFrac.own 1)
        $$ [$Hconn $Hesl $Hsend $HPa] as %okS -
      try wp_auto
      wp_for_post
      iapply HΦ
      isplitl [Hdb Hcell Hkey]
      · iexists db
        iframe Hdb Hbolt Hgen Hcell Hkey
        iexists Rk, dirk, jk, γss; iexact Hsa
      isplitl [H1]
      · iexact H1
      iexists cn, a
      iexact Hconn
    case true.false =>
      try wp_auto
      wp_apply wp_end tx false g sn cfg q.half k.tok ⟨false, ops, false⟩ T $$ [Htx] as %code ⟨-, Hend⟩
      · iframe Htx
        isimp only [Bool.false_eq_true, ↓reduceIte]
        iempintro
      try isimp only [Bool.false_eq_true, ↓reduceIte] at Hend
      icases Hend with ⟨%hcode, Hlv⟩
      ihave H1 : threadTokFrom (GF := GF) 1 $$ [Hw Hlv H2 H3]
      · iapply serve_levels k.tok true T.rw cfg.γ.lvl HT.1 hγ.2 h3
        iframe Hw Hlv H2 H3
      ihave #Hfor : (□ ansFor (GF := GF) k (Req.begin true :: ops.map Req.op ++ [Req.fin false]) A.length
          (Req.fin false) (Ans.code code)) $$ []
      · imodintro
        simp only [ansFor]
        iintro %h
        exfalso
        simp [sessW] at h
      ihave He : encOwn e_ptr [] $$ [e]
      · unfold encOwn
        iexists _
        iframe
        isplitl
        · iapply ownSlice_nil
        · iapply ownSliceCap_nil
      wp_apply wp_ebyte1 $$ [$He] as He
      unfold encOwn
      icases He with ⟨%esl, He, Hesl, Hcap⟩
      ihave Hesl : esl ↦* encAns (Ans.code code) $$ [Hesl]
      · rw [show encAns (Ans.code code) = [] ++ encByte code from rfl]
        iexact Hesl
      have hx63 : (encAns (Ans.code code)).length < 2 ^ 63 := by simp [encAns, encByte]
      imod ans_snoc cn γs k A (Ans.code code) _ (Req.fin _) HA hx63 hi $$ Hof Hauth HoksA Hlbf Hfor with
        ⟨-, -, #HPa⟩
      try wp_auto
      wp_apply wp_send c cn true a ansP (frames (A.map encAns)) esl (encAns (Ans.code code)) (DFrac.own 1)
        $$ [$Hconn $Hesl $Hsend $HPa] as %okS -
      try wp_auto
      wp_for_post
      iapply HΦ
      isplitl [Hdb Hcell Hkey]
      · iexists db
        iframe Hdb Hbolt Hgen Hcell Hkey
        iexists Rk, dirk, jk, γss; iexact Hsa
      isplitl [H1]
      · iexact H1
      iexists cn, a
      iexact Hconn

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
