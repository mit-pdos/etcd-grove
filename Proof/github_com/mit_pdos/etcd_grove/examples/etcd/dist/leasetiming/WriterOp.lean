/-
Lean-first (no Rocq counterpart).

The proof of `WriterOp.spec` (`Spec/.../leasetiming/WriterOp.lean`) at class T's slot update `ltUpd γ ltEop` and node
share `ltNodeShare γ` (`notes/lease-timing-scw-proof.md`, "Phase 5"): the system's resource is the client with the level
token (`tok sys := ⌜sys = cl⌝ ∗ levelTok 0`), the client a KV client of the view (`kvClient_of_new`). By the input's
kind:

- Get: `cli.Get(ctx, key)` (`wp_cliGetR`) at the persistent read update `ltNode_readAu` (the slot update fired at the
  KV's value of the key, kept in an invariant with a fresh token); on `nil` the reply's key-values are the state's of
  the key (`srvRangeOk_getKey`), so the value returned is `kvVal σ key`, and the token takes the slot update's result
  out (`ltRd_take`);
- Put: `cli.Txn(ctx).If(Compare(CreateRevision(own(key)), "=", 0)).Then(OpPut(key, val)).Commit()` at the plain write
  arm of `txn.Commit.spec`, its update `ltNode_putAu` (the slot update fired at the guard's output); on `nil`
  `r.Succeeded` is the guard's verdict, so the output is `putOut`;
- Idle, and every other kind: the zero `Output`, the slot update fired at once (`ltNode_fireKeep`, `baseStep_other`).

An error of the client's call answers the unknown output (`svcOp`'s right disjunct).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.WriterOp
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ctx
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.own
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.idle
public import Spec.go_etcd_io.etcd.client.v3.kv__Txn
public import Spec.go_etcd_io.etcd.client.v3.txn__If
public import Spec.go_etcd_io.etcd.client.v3.txn__Then
public import Spec.go_etcd_io.etcd.client.v3.txn__Commit
public import Spec.go_etcd_io.etcd.client.v3.Compare
public import Spec.go_etcd_io.etcd.client.v3.CreateRevision
public import Spec.go_etcd_io.etcd.client.v3.OpPut
public import Proof.go_etcd_io.etcd.client.v3.TxnPlainSpec
public import Proof.go_etcd_io.etcd.client.v3.KeyOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CompactCallsDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.NodeOps

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net client etcd_dist
open go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc

/-! ## Pure part -/

section pure
variable [GooseExts]

theorem filter_getElem0 {α : Type} (p : α → Bool) : ∀ s : List α, (s.filter p)[0]? = s.find? p
  | [] => rfl
  | a :: s => by
    cases h : p a
    · simp [h, filter_getElem0 p s]
    · simp [h]

/-- **The Get's reply's first key-value is the state's of the key.** -/
theorem kvVal_of_filter (σ : KVState) (k : GoString) (kvs : List EtcdKv)
    (h : kvs = σ.kvs.filter (fun v => decide (v.key = k))) :
    kvVal σ k = (kvs[0]?.map EtcdKv.value).getD [] := by
  subst h
  unfold kvVal kvAt
  rw [filter_getElem0]
  rfl

/-- The writer's guarded Put's transaction: its key's ownership key not created, then the put. -/
def wTxn (k v : GoString) : TxnModel :=
  { cmps := [compareM (cmpKeyM .create (k ++ go!"/own")) .eq (.num (W64 0))],
    thenOps := [.put k v (W64 0)], elseOps := [] }

theorem wTxn_wire (k v : GoString) : txnWireOf (wTxn k v) = wTxn k v := by
  simp [wTxn, txnWireOf, opWire]

theorem wTxn_ok (k v : GoString) :
    TxnModel.plain (wTxn k v) ∧ txnModelIn (txnWireOf (wTxn k v)) ∧
      txn.txnReadonly (txnWireOf (wTxn k v)) = false ∧ txn.txnPlainK (txnWireOf (wTxn k v)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro op hop; simp [wTxn] at hop; subst hop; trivial
  · intro op hop; simp [wTxn] at hop
  · intro o ho; simp [wTxn, txnWireOf, opWire] at ho
  · simp [wTxn, txnWireOf, opWire, txn.txnReadonly, txn.opIsGet]
  · apply txn.txnPlainK_of_plain
    simp [wTxn, txnWireOf, opWire, txn.txnPlain, txn.opsPlain, txn.opPlain]

theorem wTxn_size (k v : GoString) (hk : k.length ≤ 2 ^ 20) (hv : v.length ≤ 2 ^ 20) :
    txnSizeOk (txnWireOf (wTxn k v)) := by
  refine txnSizeOk_of_bounds (N := 2 ^ 20 + 4) (M := 3) ⟨?_, ?_, ?_⟩ ?_ (by decide)
  · intro c hc
    simp [wTxn, txnWireOf] at hc
    subst hc
    simp [CmpModel.bytesLe, compareM, cmpKeyM]
    omega
  · intro o ho
    simp [wTxn, txnWireOf, opWire] at ho
    subst ho
    simp only [TxnOp.bytesLe]
    omega
  · intro o ho; simp [wTxn, txnWireOf] at ho
  · simp [TxnModel.nodes, wTxn, txnWireOf, opWire, TxnOp.nodes]

/-- **The writer's guard** (`CreateRevision(k/own) = 0`): when it holds, `k/own` is absent or uncreated (R2's
ownership branches have it created). -/
theorem wTxn_guard (σ : KVState) (k v : GoString) (h : txn.txnOk σ.kvs (txnWireOf (wTxn k v)) = true) :
    ∀ kv, kvAt σ (k ++ go!"/own") = some kv → kv.createRev = W64 0 := by
  intro kv hkv
  rw [wTxn_wire] at h
  unfold kvAt at hkv
  have hm : kv ∈ σ.kvs.filter (fun w => inRange (k ++ go!"/own") [] w.key) :=
    List.mem_filter.2 ⟨mvcc.findKey_mem hkv, by simp [inRange, mvcc.findKey_key hkv]⟩
  have hne : σ.kvs.filter (fun w => inRange (k ++ go!"/own") [] w.key) ≠ [] := List.ne_nil_of_mem hm
  simp only [txn.txnOk, wTxn, List.all_cons, List.all_nil, Bool.and_true, cmpHolds, compareM, cmpKeyM] at h
  rw [if_neg hne, List.all_eq_true] at h
  have h1 := h kv hm
  simp only [cmpKv, CmpOp.holds, int64Cmp, cmpSign] at h1
  by_cases hb : kv.createRev = W64 0
  · exact hb
  · exfalso
    by_cases ha : sint.Z kv.createRev < sint.Z (W64 0)
    · rw [decide_eq_true ha] at h1; simp at h1
    · rw [decide_eq_false ha, decide_eq_false hb] at h1; simp at h1

theorem ltRegKeys_length {k : GoString} (h : k ∈ ltRegKeys) : k.length ≤ 70 := by
  unfold ltRegKeys ltKeys at h
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 h
  have := fmtInt_length_le (W64 (n : Int)) (W64 10)
  simp only [List.length_append]
  have h1 : (go!"lt/").length = 3 := rfl
  have h2 : (go!"k").length = 1 := rfl
  omega

theorem ltTxnOpOf_put (k v : GoString) : txnOpOf (opPutModel k v []) = some (.put k v (W64 0)) := by
  simp [txnOpOf, opPutModel, opFold, OpFull.putInit, OpFull.newOp, OpModel.zero]

theorem ltNot_putPanics (k v : GoString) : ¬ (opPutModel k v []).putPanics := by
  simp [OpFull.putPanics, opPutModel, opFold, OpFull.putInit, OpFull.newOp, OpModel.zero]

end pure

/-! ## One-element slices -/

section slices
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **One comparison** (an `If(c)`'s variadic slice). -/
theorem ltCmpsAt_one (sl : GoSlice) (c : go_etcd_io.etcd.client.v3.Cmp) (m : CmpModel) :
    sl ↦*□ [c] ∗ cmpAt (GF := GF) c m ⊢ cmpsAt sl [m] := by
  iintro ⟨#Hsl, #H1⟩
  iunfold cmpsAt
  iexists [c]
  iframe Hsl
  isplitr
  · ipureintro; rfl
  imodintro
  iintro %i %c' %m' %Hc %Hm
  rcases i with _ | i
  · cases Hc; cases Hm; iexact H1
  · simp at Hc

/-- **One operation** (a `Then(op)`'s variadic slice). -/
theorem ltOpsAt_one (sl : GoSlice) (v1 : go_etcd_io.etcd.client.v3.Op) (o1 : OpFull) :
    sl ↦*□ [v1] ∗ opFullAt (GF := GF) v1 o1 ⊢ opsAt sl [o1] := by
  iintro ⟨#Hsl, #H1⟩
  iunfold opsAt
  iexists [v1]
  iframe Hsl
  isplitr
  · ipureintro; rfl
  imodintro
  iintro %i %v %o %Hv %Ho
  rcases i with _ | i
  · cases Hv; cases Ho; iexact H1
  · simp at Hv

end slices

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

set_option maxHeartbeats 3200000 in
theorem WriterOp.wp_proof (γ : LtNames)
    (wp_ctx : ctx.spec (GF := GF) (hG := hG))
    (wp_own : own.spec (GF := GF) (hG := hG))
    (wp_idle : idle.spec (GF := GF) (hG := hG))
    (wp_KV_Get : kv.Get.spec (GF := GF) (hG := hG))
    (wp_Txn : kv.Txn.spec (GF := GF) (hG := hG))
    (wp_If : EtcdGrove.txn.If.spec (GF := GF) (hG := hG))
    (wp_Then : EtcdGrove.txn.Then.spec (GF := GF) (hG := hG))
    (wp_Commit : EtcdGrove.txn.Commit.spec (GF := GF) (hG := hG))
    (wp_Compare : Compare.spec (GF := GF) (hG := hG))
    (wp_CreateRevision : CreateRevision.spec (GF := GF) (hG := hG))
    (wp_OpPut : OpPut.spec (GF := GF) (hG := hG)) :
    WriterOp.spec (GF := GF) (hG := hG) (fun _ => ltUpd γ ltEop) (ltNodeShare γ) := by
  intro Γ a eps V cl hvok
  obtain ⟨hauth, -, -, hAs⟩ := hvok
  iintro ⟨#Hpkg, #Hcl, HN⟩
  iunfold ltNodeShare at HN
  icases HN with ⟨%γn, #Hinv⟩
  iunfold ltClient at Hcl
  icases Hcl with ⟨#Hnc, #Hnp, #Hm⟩
  ihave ⟨%api, #Hkc⟩ := kvClient_of_new cl eps V Γ $$ [Hnc Hnp Hm]
  · iframe #
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Hkv := isKv_of_kvClientAt cl api eps V Γ hauth $$ Hkc
  ihave #Hkv' := Hkv
  iunfold isKv at Hkv'
  icases Hkv' with ⟨%addrs, #Hko, -, -⟩
  ihave #Hkc' := Hkc
  iunfold kvClientAt at Hkc'
  icases Hkc' with ⟨-, -, #Hkvf, -⟩
  ihave #Hnil := optsAt_nil (GF := GF)
  ihave #Hnil' := optsAt_res slice.nil [] iprop(True) $$ Hnil
  imodintro
  iexists (fun sys => iprop(⌜sys = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty) #cl⌝ ∗ levelTok 0))
  isplitl []
  rotate_left
  · dsimp only
    iintro Hlt
    iframe Hlt
    ipureintro; rfl
  unfold svcOp
  iintro %sys %x %i %Φ
  dsimp only [ltSvc]
  iintro !> %Φr ⟨⟨%Hsys, Hlt⟩, %Hx, Hupd, -⟩ HΦr
  subst Hsys
  subst Hx
  iunfold ltUpd at Hupd
  icases Hupd with ⟨%hin, Hupd⟩
  wp_func_call
  wp_call
  wp_auto
  wp_if_destruct
  · ----------------------------------------------------------------------------------------------
    -- Get
    have hk0 : i.Kind' = W64 0 := Hif
    simp only [ltIsWrite, hk0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    icases Hupd with #HL
    iapply fupd_wp
    imod token_alloc (GF := GF) with ⟨%γt, Htok⟩
    imodintro
    ihave #Hau := ltNode_readAu γ γn Γ i hk0 hin Φ γt $$ Hinv HL
    wp_apply (wp_ctx hAs) as %gctx %gcd %gcancel ⟨#Hgcancel, #Hgctx, #Hgce⟩
    (try wp_auto)
    have hsz : opSizeOk (opGetModel i.Key' []) :=
      opSizeOk_opGetModel (K := 70) (E := 0) (V := 0) (optsKeep_nil _ _ _) (ltRegKeys_length hin.1)
        (by decide)
    wp_apply (etcd_dist_client.wp_cliGetR wp_KV_Get cl api eps V Γ gctx gcd i.Key' slice.nil [] iprop(True)
        (fun σ => iprop(inv ltRdN (iprop(Φ (readOut (kvVal σ i.Key')) ∨ token γt))))
        ⟨by unfold opGetPanics opFold OpFull.newOp; simp, rfl⟩ rfl hsz hauth)
      $$ [Hlt] as %gresp %gerr ⟨Hlt, -, Hget⟩
    · iframe Hlt
      iframe #
      try isplitl []
      try itrivial
      rw [show (opGetModel i.Key' []).base.sortSet = false from rfl]
      iapply sortNamesIf_false
    (try wp_auto)
    wp_apply Hgcancel
    icases Hget with (⟨%Hgerr, %m, %σ, #Hmsg, #HQ, %Hsel⟩ | %Hgfail)
    rotate_left
    · obtain ⟨Hgerr, -⟩ := Hgfail
      cases gerr with
      | nil => exact absurd rfl Hgerr
      | ok ei => ?_
      wp_auto
      iapply HΦr
      iframe Hlt
      iright; ipureintro; rfl
    subst Hgerr
    wp_auto_lc 1
    imod ltRd_take _ γt ⊤ (by simp) $$ HQ Htok with HΦ
    imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 HΦ with HΦ
    have Hsel' : txn.srvRangeOk (rangeWireOf (opGetModel i.Key' [])) σ.kvs m.kvs m.more := by
      have h := Hsel.1
      have e : (σ.at (σ.readRev (W64 0))).kvs = σ.kvs := by
        have hrr : σ.readRev (W64 0) = σ.rev := by simp [KVState.readRev]
        rw [hrr]; rfl
      rw [e] at h
      exact h
    have h1 := (srvRangeOk_getKey i.Key' σ.kvs m.kvs m.more Hsel').1
    have hval := kvVal_of_filter σ i.Key' m.kvs h1
    iunfold rangeRespMsg at Hmsg
    icases Hmsg with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhf, #Hkvf', #Hsl, #Hkvs, #Hmore, #Hcount⟩
    iunfold txn.kvsIs at Hkvs
    icases Hkvs with ⟨%Hlen, #Hall⟩
    ihave %Hsll := ownSlice_len _ _ _ $$ Hsl
    cases hkv : m.kvs with
    | nil =>
      have Hz : decide (sl.len = W64 0) = true := by
        rw [decide_eq_true_iff]
        have hl := Hsll.1
        rw [Hlen, hkv] at hl
        simp at hl
        word
      rw [hkv] at hval
      wp_auto
      simp only [Hz]
      wp_auto
      iapply HΦr
      iframe Hlt
      ileft
      iexists readOut []
      isplitr
      · ipureintro; rfl
      simp only [hval, List.getElem?_nil, Option.map_none, Option.getD_none]
      iexact HΦ
    | cons kv0 rest =>
      have Hp0' : ∃ p0, ps[0]? = some p0 := by
        have : 0 < ps.length := by rw [Hlen, hkv]; simp
        exact ⟨ps[0], List.getElem?_eq_getElem this⟩
      obtain ⟨p0, Hp0⟩ := Hp0'
      have Hk0 : (kv0 :: rest)[0]? = some kv0 := rfl
      ihave #Hkv0 := Hall $$ %0 %p0 %kv0 %Hp0 %Hk0
      iunfold txn.kvIs at Hkv0
      icases Hkv0 with ⟨%kSl, %vSl, -, -, -, -, -, #HvF, #HvS, -⟩
      have Hne : decide (sl.len = W64 0) = false := by
        rw [decide_eq_false_iff_not]
        intro he
        have hl := Hsll.1
        rw [he] at hl
        have : 0 < ps.length := List.length_pos_of_mem (List.mem_of_getElem? Hp0)
        rw [hl] at this
        exact absurd this (by decide)
      wp_auto
      simp only [Hne]
      wp_auto
      have Hbnd : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by
        have := Hsll.1
        have : 0 < ps.length := List.length_pos_of_mem (List.mem_of_getElem? Hp0)
        constructor <;> word
      simp only [Hbnd, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index _ (sint.Z (W64 0)) _ DFrac.discard p0 Hbnd.1 $$ [Hsl] as -
      · iframe Hsl; ipureintro; exact Hp0
      wp_apply wp_bytes_to_string vSl kv0.value DFrac.discard $$ [HvS] as -
      · iframe #
      (try wp_auto)
      rw [hkv] at hval
      iapply HΦr
      iframe Hlt
      ileft
      iexists readOut kv0.value
      isplitr
      · ipureintro; rfl
      simp only [hval, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
      iexact HΦ
  wp_if_destruct
  · ----------------------------------------------------------------------------------------------
    -- Put
    have hk1 : i.Kind' = W64 1 := Hif
    have hk0' : i.Kind' ≠ W64 0 := by rw [hk1]; decide
    simp only [ltIsWrite, hk0', decide_false, Bool.not_false, ↓reduceIte]
    ihave Hau := ltNode_putAu γ γn Γ i hk1 hin (txnWireOf (wTxn i.Key' i.Val')) (by rw [wTxn_wire]; rfl)
      (by rw [wTxn_wire]; rfl) (fun σ h => wTxn_guard σ i.Key' i.Val' h) Φ $$ Hinv Hupd
    wp_apply (wp_ctx hAs) as %pctx %pcd %pcancel ⟨#Hpcancel, #Hpctx, #Hpce⟩
    (try wp_auto)
    wp_apply (wp_OpPut i.Key' i.Val' slice.nil []) as %op1 #Hop1
    · iframe #
      ipureintro; exact ltNot_putPanics _ _
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %tsl ⟨Htsl, -⟩
    ipersist Htsl
    ihave #Htops := ltOpsAt_one (GF := GF) _ op1 (opPutModel i.Key' i.Val' []) $$ [Htsl Hop1]
    · iframe #
    (try wp_auto)
    wp_apply wp_own
    (try wp_auto)
    wp_apply (wp_CreateRevision (i.Key' ++ go!"/own")) as %c0 #Hc0
    (try wp_auto)
    wp_apply (wp_Compare c0 _ go!"=" .eq _ (.num (W64 0))) as %cc #Hcc
    · iframe #
      ipureintro
      exact ⟨by unfold cmpOpOf; simp, W64 0, Or.inr rfl, rfl⟩
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %csl ⟨Hcsl, -⟩
    ipersist Hcsl
    ihave #Hcmps := ltCmpsAt_one (GF := GF) _ cc _ $$ [Hcsl Hcc]
    · iframe #
    (try wp_auto)
    rw [go_etcd_io.etcd.client.v3.Client.TypeAssumptions.ptr_Txn_unfold.method_unfold]
    wp_pures
    wp_auto
    wp_apply (wp_Txn api addrs pctx pcd) as %tv ⟨%tp, %Htv, Hobj, #Hkt⟩
    · iframe #
    subst Htv
    (try wp_auto)
    wp_apply (wp_If tp addrs pctx pcd TxnBuild.empty _ _) $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro; exact ⟨rfl, rfl, rfl⟩
    (try wp_auto)
    wp_apply ((EtcdGrove.txn.Then.spec_plain wp_Then) tp _ pctx pcd _ _ _ [.put i.Key' i.Val' (W64 0)])
      $$ [Hobj] as Hobj
    · iframe #
      iframe Hobj
      ipureintro
      exact ⟨by simp [ltTxnOpOf_put], rfl, rfl⟩
    ihave Hobj : txnObjAt (GF := GF) tp addrs pctx pcd ⟨wTxn i.Key' i.Val', true, true, false⟩ $$ [Hobj]
    · iExactEq Hobj
      simp [TxnModel.empty, wTxn, compareM, cmpKeyM]
    (try wp_auto)
    obtain ⟨hp, hin', hro, hpk⟩ := wTxn_ok i.Key' i.Val'
    have hsz := wTxn_size i.Key' i.Val' (by have := ltRegKeys_length hin.1; omega)
      (by have := hin.2; omega)
    ihave #HkvW := client.isKv_W api Γ.kv none false $$ Hkv
    wp_apply (wp_Commit tp addrs api Γ.kv none false pctx pcd ⟨wTxn i.Key' i.Val', true, true, false⟩
        (fun σ => Φ (putOut (txn.txnOk σ.kvs (txnWireOf (wTxn i.Key' i.Val')))))) $$ [Hlt Hobj Hau]
      as %resp %err ⟨Hlt, Hout⟩
    · iframe Hlt Hobj
      iframe #
      isplitl []
      · ipureintro; exact txnCommitPre_of_plain _ hp hin'
      isplitl []
      · ipureintro; exact fun _ => KVOp.inWO_none _
      isplitl [Hau]; rotate_left
      · ipureintro; exact hsz
      simp only [intuitionisticallyIf]
      iright; iright; iright; ileft
      isplitl []
      · ipureintro; exact ⟨hro, hpk⟩
      iexact Hau
    (try wp_auto)
    wp_apply Hpcancel
    icases Hout with (⟨%Herr, %mr, %σ, #Hmr, HQ, %Hσ, -⟩ | ⟨%Herr, -, -⟩)
    · subst Herr
      obtain ⟨hok, -⟩ := Hσ
      simp only [hro, Bool.false_eq_true, ↓reduceIte]
      iunfold txnRespMsg at Hmr
      icases Hmr with ⟨%Hnn, %h, %sl, %ps, #Hh, #Hhf, #Hsucc, #Hrs, #Hsl, #Hms⟩
      wp_auto
      have hok' : mr.succeeded = txn.txnOk σ.kvs (txnWireOf (wTxn i.Key' i.Val')) := hok
      cases hs : mr.succeeded
      · rw [hs] at hok'
        rw [← hok']
        wp_auto
        iapply HΦr
        iframe Hlt
        ileft
        iexists putOut false
        iframe HQ
        ipureintro; rfl
      · rw [hs] at hok'
        rw [← hok']
        wp_auto
        iapply HΦr
        iframe Hlt
        ileft
        iexists putOut true
        iframe HQ
        ipureintro; rfl
    · obtain ⟨Hne, -⟩ := Herr
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei => ?_
      wp_auto
      iapply HΦr
      iframe Hlt
      iright; ipureintro; rfl
  -- Idle, and the other kinds: the zero output, the slot update fired at once
  have hk0' : i.Kind' ≠ W64 0 := by assumption
  have hk1' : i.Kind' ≠ W64 1 := by assumption
  simp only [ltIsWrite, hk0', decide_false, Bool.not_false, ↓reduceIte]
  have hb : ∀ st, baseStep st i (zero_val Output) st :=
    fun st => baseStep_other st i _ hk0' hk1' (by
      have hz : (zero_val Output).Val'.length = 0 := rfl
      simp [outputBytes, encBool, encU64_length, encStr, hz])
  iapply fupd_wp
  imod ltNode_fireKeep γ γn Γ i (zero_val Output) Φ hb $$ Hinv Hupd with HΦ
  imodintro
  wp_if_destruct
  · wp_apply wp_idle
    (try wp_auto)
    iapply HΦr
    iframe Hlt
    ileft
    iexists zero_val Output
    iframe HΦ
    ipureintro; rfl
  · iapply HΦr
    iframe Hlt
    ileft
    iexists zero_val Output
    iframe HΦ
    ipureintro; rfl

end proof

end leasetiming
end EtcdGrove
end Perennial
