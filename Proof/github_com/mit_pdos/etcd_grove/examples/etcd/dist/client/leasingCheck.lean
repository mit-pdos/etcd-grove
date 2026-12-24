/- The proof of `leasingCheck` (`Spec/.../client/leasingCheck.lean`). Lean-first (no Rocq counterpart). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.leasingCheck
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorOf
public import Spec.go_etcd_io.etcd.client.v3.OpGet
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseOp__GetResponseRange
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.go_etcd_io.raft.v3.FrameH

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client leasing go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

set_option hygiene false in
/-- The check passed: the counters, and the revision it read at. -/
local macro "countAndReturn" : tactic => `(tactic| (
  iunfold isLeasingCount at Hcnt
  icases Hcnt with ⟨%γm, #Hmu⟩
  wp_apply wp_Lock γm _ (leasingCountInv cnt) $$ [$(frameH `Hsync) $(frameH `Hmu)] as ⟨Hown, Hci⟩
  iunfold leasingCountInv at Hci
  icases Hci with ⟨%a, %b, Ha, Hb⟩
  (try wp_auto)
  wp_if_destruct
  all_goals
    (try wp_auto)
    wp_apply wp_Unlock γm _ (leasingCountInv cnt) $$ [Hown Ha Hb]
    · iframe Hmu Hown
      inext
      iapply leasingCountInv_close cnt
      iframe Ha Hb
    (try wp_auto)
    iapply HΦ; iframe))

set_option maxHeartbeats 6400000 in
theorem leasingCheck.wp_proof
    (hGet : EtcdGrove.OpGet.spec (GF := GF) (hG := hG))
    (hGRR : EtcdGrove.ResponseOp.GetResponseRange.spec (GF := GF) (hG := hG))
    (wp_mirrorOf : mirrorOf.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    leasingCheck.spec (GF := GF) (hG := hG) := by
  intro γ ℓ ctx cs cl key resp seen cnt R c n
  letI : EtcdModel GF := etcdModelOfKV γ
  intro hpfx hkl hnR
  wp_start as ⟨Hlt, #Hctx, #HctxC, #Hrd, #Hinv, Hh, #Hrep, #Hat, #HR, #Hcnt⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hnil := optsAt_nil (GF := GF)
  iunfold lwReader at Hrd
  icases Hrd with ⟨%kv, #Hkvf, #HTxn⟩
  iunfold lwReply at Hrep
  icases Hrep with ⟨%rh, %rsl, %rps, #Hrh, #Hrrev, #Hrkvs, #Hrsl, #Hrat⟩
  (try wp_auto)
  -- the transaction: the lease record and the key
  wp_apply hGet (go!"le/" ++ key) slice.nil [] $$ [$Pcli $Hnil] as %op1 #Hop1
  · ipureintro; exact concurrency.keyOp_not_panics
  (try wp_auto)
  wp_apply hGet key slice.nil [] $$ [$Pcli $Hnil] as %op2 #Hop2
  · ipureintro; exact concurrency.keyOp_not_panics
  (try wp_auto)
  wp_apply wp_slice_literal (l := [op1, op2])
  isplitr
  · ipureintro; rfl
  iintro %slT ⟨HslT, -⟩
  ipersist HslT
  (try wp_auto)
  iunfold isEtcdTxnKVOn at HTxn
  wp_apply HTxn $$ %ctx %cs [$Hctx $HctxC] as %t ⟨%B, HB, #HBs⟩
  iunfold txnBuilderSpecOn at HBs
  iunfold txnBuilderSpecFor at HBs
  icases HBs with ⟨-, #HThen, -, #HCommit⟩
  (try wp_auto)
  have hops : ([opGetModel (go!"le/" ++ key) [], opGetModel key []] : List OpFull).map txnOpOf =
      (lwCheckTxn key).thenOps.map some := by
    simp [lwCheckTxn, keyGet_txnOpOf]
  ihave #HTat := opsAt_leaves (GF := GF) _ _ _ hops $$ []
  · unfold opsAt
    iexists [op1, op2]
    iframe HslT
    isplitr
    · ipureintro; rfl
    imodintro
    iintro %i %v %oo %Hv %Ho'
    rcases i with _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at Hv Ho'; subst Hv Ho'; iexact Hop1
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at Hv Ho'
      subst Hv Ho'; iexact Hop2
    · simp at Hv
  wp_apply_raw HThen $$ %TxnBuild.empty %_ %_ %((lwCheckTxn key).thenOps) [$HB $HTat]
  · ipureintro
    exact ⟨txnOps_leaves _ _ hops, rfl, rfl⟩
  inext
  iintro HB
  (try wp_auto)
  ihave HB := txnBuild_conv B _ (TxnBuild.mk (lwCheckTxn key) false true false) (by rfl) $$ HB
  wp_apply HCommit $$ %_ %R [$Hlt $HB $HR] as %now %err ⟨Hlt, Hres⟩
  · ipureintro
    refine ⟨TxnModel.under_nil _, ?_, rfl⟩
    refine txnSizeOk_of_bounds (N := 2 ^ 20 + 3) (M := 2) ⟨?_, ?_, ?_⟩ (by simp [lwCheckTxn, TxnModel.nodes, TxnOp.nodes]) (by decide)
    · simp [lwCheckTxn]
    · intro o ho
      simp only [lwCheckTxn, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> (simp [TxnOp.bytesLe, op_simps]; try omega)
    · simp [lwCheckTxn]
  iunfold txnCommitResultO at Hres
  icases Hres with (⟨%Hne, -, -⟩ | ⟨%Heq, Hok⟩)
  · -- an error: nothing is checked
    cases err with
    | nil => exact absurd rfl Hne
    | ok e => ?_
    (try wp_auto)
    iapply HΦ; iframe
  subst Heq
  iunfold txnCommitOk at Hok
  icases Hok with ⟨%r, %s, %hm, %Hrev, Hresp, -, %Hfacts, #Hts⟩
  obtain ⟨Hlo, Hr0, Hrmax, Hwf⟩ := Hfacts
  have hRr : sint.Z R ≤ sint.Z r := Hlo rfl
  obtain ⟨h1, h2, h3, h4⟩ := lwCheckTxn_run key r s
  rw [show (TxnBuild.mk (lwCheckTxn key) false true false).model = lwCheckTxn key from rfl]
  rw [h4]
  simp only [h1, h2, h3, TxnModel.branch, ite_true]
  ihave #Hs := txnStates_read [] r s s $$ Hts
  -- nobody changed the key since the holder's revision, while its lease record was there
  imod (leaseHolder_quiet γ ℓ key n r s (by omega)) $$ [$Hinv $Hh] with ⟨Hh, #Hq⟩
  · iexact Hs
  rw [hpfx]
  have hnw : sint.Z (W64 (n : Int)) = n := by word
  ihave #Hq' := leaseQuiet_mono lwPfx key _ _ R r (by rw [hnw]; exact hnR) (Int.le_refl _) $$ Hq
  simp only [lwCheckTxn]
  iunfold txnRespOwn at Hresp
  icases Hresp with ⟨%hdr, %osl, %ps, #HH, #Hhdr, -, #HRs, #Hps, Hops⟩
  icases txnOpsRespOwn_len2 $$ Hops with ⟨%p0, %p1, %Hpseq, Hops⟩
  subst Hpseq
  icases txnOpsRespOwn_two $$ Hops with ⟨Hop0, Hop1⟩
  icases (txnOpRespOwn_get p0 _ _ _).1 $$ Hop0 with ⟨%Hp0, %w0, %rr0, #Hw0, #Hrr0, %Hrn0, Hb0⟩
  icases (txnOpRespOwn_get p1 _ _ _).1 $$ Hop1 with ⟨%Hp1, %w1, %rr1, #Hw1, #Hrr1, %Hrn1, Hb1⟩
  iunfold rangeRespOwn at Hb0
  icases Hb0 with ⟨%hh0, -, Hb0⟩
  iunfold rangeRespOwn at Hb1
  icases Hb1 with ⟨%hh1, -, Hb1⟩
  iunfold rangeBodyOwn at Hb0
  icases Hb0 with ⟨%sl0, %cs0, %more0, Hk0, Hsl0, -, Hcs0, %Hkvs0, -, -⟩
  iunfold rangeBodyOwn at Hb1
  icases Hb1 with ⟨%sl1, %cs1, %more1, Hk1, Hsl1, -, Hcs1, %Hkvs1, -, -⟩
  have hl0 := keyGet_kvs _ s _ Hwf Hkvs0
  have hl1 := keyGet_kvs _ s _ Hwf Hkvs1
  ipersist Hk0
  ipersist Hsl0
  ipersist Hk1
  ipersist Hsl1
  iunfold hdrFull at Hhdr
  icases Hhdr with ⟨-, -, -, #Hnrev, -, -⟩
  ihave %Hsz0 := ownSlice_len _ _ _ $$ Hsl0
  ihave %Hsz1 := ownSlice_len _ _ _ $$ Hsl1
  ihave %Hrsz := ownSlice_len _ _ _ $$ Hrsl
  ihave %Hpsz := ownSlice_len _ _ _ $$ Hps
  iunfold kvPtrsAt at Hrat
  icases Hrat with ⟨%Hrlen, #Hrall⟩
  have ho0 : (0 : Int) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z osl.len := by
    have := Hpsz.1; simp at this; constructor <;> word
  have ho1 : (0 : Int) ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z osl.len := by
    have := Hpsz.1; simp at this; constructor <;> word
  (try wp_auto)
  (try simp only [ho0, _root_.and_self, ↓reduceIte])
  wp_apply wp_load_slice_index osl (sint.Z (W64 0)) [p0, p1] DFrac.discard p0 ho0.1 $$ [Hps] as -
  · iframe #; ipureintro; rfl
  (try wp_auto)
  wp_apply hGRR p0 w0 rr0 $$ [$Ppb $Hw0 $Hrr0]
  · ipureintro; exact Hp0
  (try wp_auto)
  cases hrec : kvOf s (go!"le/" ++ key) with
  | none =>
    -- no lease record: nothing is checked
    rw [hrec] at hl0
    have hc0 : cs0 = [] := by simpa using hl0
    subst hc0
    have hz : sl0.len = W64 0 := by have := Hsz0.1; simp at this; word
    (try simp only [hz, _root_.decide_true, ↓reduceIte])
    (try wp_auto)
    iapply HΦ; iframe
  | some lv =>
  rw [hrec] at hl0
  obtain ⟨c0, rfl, hcv0⟩ : ∃ c0, cs0 = [c0] ∧ c0.kv = lv := by
    rcases cs0 with _ | ⟨c0, _ | ⟨c1, cs0⟩⟩ <;> simp at hl0
    exact ⟨c0, rfl, hl0⟩
  have hz0 : sint.Z sl0.len = 1 := by have := Hsz0.1; simp at this; word
  have hnz : ¬ (sl0.len = W64 0) := by intro h; rw [h] at hz0; exact absurd hz0 (by decide)
  have hi0 : (0 : Int) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl0.len := by rw [hz0]; decide
  icases (BigSepL.bigSepL_cons).1 $$ Hcs0 with ⟨Hc0, -⟩
  iunfold cachedKvOwn at Hc0
  icases Hc0 with ⟨-, -, -, Hcr0, -, -, -, -, -⟩
  rw [hcv0]
  (try simp only [hnz, _root_.decide_false, Bool.false_eq_true, ↓reduceIte])
  (try wp_auto)
  (try simp only [hi0, _root_.and_self, ↓reduceIte])
  wp_apply wp_load_slice_index sl0 (sint.Z (W64 0)) ([c0].map CachedKv.p) DFrac.discard c0.p hi0.1 $$ [Hsl0] as -
  · iframe #; ipureintro; rfl
  (try wp_auto)
  by_cases hgt : sint.Z R < sint.Z lv.createRev
  · -- the record is newer than the reply
    (try simp only [hgt, _root_.decide_true, ↓reduceIte])
    (try wp_auto)
    iapply HΦ; iframe
  (try simp only [hgt, _root_.decide_false, Bool.false_eq_true, ↓reduceIte])
  -- it has lived since the reply: the key is the reply's
  ihave %Hkey := leasedAt_stable lwPfx key R r c s lv hRr hrec (by omega) $$ [$Hat $Hq' $Hs]
  rw [Hkey] at hl1
  (try wp_auto)
  (try simp only [ho1, _root_.and_self, ↓reduceIte])
  wp_apply wp_load_slice_index osl (sint.Z (W64 1)) [p0, p1] DFrac.discard p1 ho1.1 $$ [Hps] as -
  · iframe #; ipureintro; rfl
  (try wp_auto)
  wp_apply hGRR p1 w1 rr1 $$ [$Ppb $Hw1 $Hrr1]
  · ipureintro; exact Hp1
  (try wp_auto)
  have hlens : rsl.len = sl1.len := by
    have h1 := Hrsz.1
    have h2 := Hsz1.1
    have h3 : cs1.length = c.toList.length := by rw [← hl1]; simp
    simp at h2
    rw [Hrlen] at h1
    word
  (try simp only [hlens, _root_.decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte])
  (try wp_auto)
  cases c with
  | none =>
    have hc1 : cs1 = [] := by simpa using hl1
    subst hc1
    have hz : sl1.len = W64 0 := by have := Hsz1.1; simp at this; word
    have h01 : ¬ (W64 0 = W64 1) := by decide
    (try simp only [hz, h01, _root_.decide_false, Bool.false_eq_true, ↓reduceIte])
    (try wp_auto)
    countAndReturn
  | some v =>
    obtain ⟨c1, rfl, hcv1⟩ : ∃ c1, cs1 = [c1] ∧ c1.kv = v := by
      rcases cs1 with _ | ⟨c1, _ | ⟨c2, cs1⟩⟩ <;> simp at hl1
      exact ⟨c1, rfl, hl1⟩
    have hz : sl1.len = W64 1 := by have := Hsz1.1; simp at this; word
    have hz' : sint.Z sl1.len = 1 := by rw [hz]; decide
    have hi1 : (0 : Int) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl1.len := by rw [hz']; decide
    have hir : (0 : Int) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z rsl.len := by rw [hlens]; exact hi1
    obtain ⟨q, rfl⟩ : ∃ q, rps = [q] := by
      rcases rps with _ | ⟨q, _ | ⟨q2, rps⟩⟩ <;> simp at Hrlen
      exact ⟨q, rfl⟩
    ihave #Hrv := Hrall $$ %0 %q %v %rfl %rfl
    icases (BigSepL.bigSepL_cons).1 $$ Hcs1 with ⟨Hc1, -⟩
    imod kvValAt_of_own c1 $$ Hc1 with #Hc1
    rw [hcv1]
    (try simp only [hz, _root_.decide_true, ↓reduceIte])
    (try wp_auto)
    rw [hz] at hi1
    (try simp only [hir, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index rsl (sint.Z (W64 0)) [q] DFrac.discard q hir.1 $$ [Hrsl] as -
    · iframe #; ipureintro; rfl
    (try wp_auto)
    wp_apply wp_mirrorOf q v $$ [Hrv]
    · iframe #
    (try wp_auto)
    (try simp only [hz, hi1, _root_.and_self, ↓reduceIte])
    wp_apply wp_load_slice_index sl1 (sint.Z (W64 0)) ([c1].map CachedKv.p) DFrac.discard c1.p hi1.1 $$ [Hsl1] as -
    · iframe #; ipureintro; rfl
    (try wp_auto)
    wp_apply wp_mirrorOf c1.p v $$ [Hc1]
    · iframe #
    (try wp_auto)
    (try simp only [_root_.decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte])
    (try wp_auto)
    countAndReturn

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
