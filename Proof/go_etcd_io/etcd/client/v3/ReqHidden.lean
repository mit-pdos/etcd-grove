/-
**What the server's request premises add to the fields, from a request the gRPC runtime decoded** (2026-12-23, #91):
`EtcdServer.Put`, `DeleteRange` and `Txn` marshal their request, so `kvServer`'s methods take, besides the fields
(`txn.putRequestIsU`, `txn.deleteRangeRequestIsU`, `v3rpc.txnReqIsU`), what `proto.Marshal` needs: its
unknown fields valid, its hidden cells in protobuf's invariant and its encoded size below `reqSizeMax`
(`putReqMarshalOk`, `delRangeReqMarshalOk`), and for a transaction the codec's frozen message whose content holds it
(`v3rpc.txnReqHidden`). The received models (`putReqRecvU`, `delRangeReqRecvU`,
`txnReqRecvU`) give them. A transaction's model forgets a put's lease under `IgnoreLease`, which the last needs:
it comes from the agreement of the two readings of the same cells (`reqOpsRoC_wireOk`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.ReqRecv
public import Proof.go_etcd_io.etcd.client.v3.LeaseRequestCodec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ReqSizeGrpc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseGrant
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRevoke

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

/-! ## The content's two readings (heap-free) -/

/-- The server's reading of a comparison is the client's. -/
theorem cmpOfC_eq (c : CmpC) : apply.cmpOfC c = cmpToM c := by
  rcases c with ⟨r, t, k, _ | (v | v | v | v | v), e, u⟩ <;> rfl

/-- A comparison the client's model holds is one the server's holds. -/
theorem cmpCOk_of_okM (c : CmpC) (h : cmpOkM c) (hk : c.key.length < grpcMsgMax) : apply.cmpCOk c := by
  obtain ⟨ht, hr, hf⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hr]; cases cmpOpOfCode c.result <;> decide
  · rw [← ht]; cases cmpTargetOfCode c.target <;> decide
  · intro t h
    rw [← ht]
    revert hf h
    generalize cmpTargetOfCode c.target = T
    rcases c.targetUnion with _ | (v | v | v | v | v) <;> cases T <;>
      simp only [apply.cmpTUCode, cmpTUFits, CmpTarget.code, Option.some.injEq, reduceCtorEq, false_implies,
        implies_true, true_implies, false_implies] <;> (intro h; exact h.symm)
  · unfold apply.keyFits; have := lt_of_lt_grpcMsgMax hk; omega

mutual
/-- The server's reading of a transaction's content has the client's model. -/
theorem txnOfC_toModel : ∀ t : TxnReqC, (apply.txnOfC t).toModel = txnReqToM t
  | .mk cs ss fs _ => by
    simp only [apply.txnOfC, txn.TxnModelW.toModel, txnReqToM, reqOpsOfC_toOps ss, reqOpsOfC_toOps fs,
      List.map_congr_left (fun c _ => cmpOfC_eq c)]
theorem reqOpOfC_toOp : ∀ c : ReqOpC, (apply.reqOpOfC c).toOp = reqOpToM c
  | ⟨none, _⟩ => rfl
  | ⟨some (.range _), _⟩ => rfl
  | ⟨some (.put _), _⟩ => rfl
  | ⟨some (.delRange _), _⟩ => rfl
  | ⟨some (.txn t), _⟩ => by
    simp only [apply.reqOpOfC, reqOpToM, txn.TxnOpW.toOp, ← txnOfC_toModel t, txn.TxnModelW.toModel]
theorem reqOpsOfC_toOps : ∀ cs : List ReqOpC, txn.TxnOpW.toOps (apply.reqOpsOfC cs) = reqOpsToM cs
  | [] => rfl
  | c :: cs => by
    simp only [apply.reqOpsOfC, txn.TxnOpW.toOps, reqOpsToM, reqOpOfC_toOp c, reqOpsOfC_toOps cs]
end

mutual
/-- **A transaction's content the client's model holds, below grpc's limit, is one the server's holds.** -/
theorem txnReqCOk_of_okM : ∀ t : TxnReqC, txnReqOkM t → txnWireLen (txnReqToM t) < grpcMsgMax →
    apply.txnReqCOk t
  | .mk cs ss fs _, h, hw => by
    simp only [txnReqOkM] at h
    simp only [txnReqToM, txnWireLen] at hw
    simp only [apply.txnReqCOk]
    refine ⟨fun c hc => cmpCOk_of_okM c (h.1 c hc) ?_, reqOpsCOk_of_okM ss h.2.1 (by omega),
      reqOpsCOk_of_okM fs h.2.2 (by omega)⟩
    have hle : cmpWireLen (cmpToM c) ≤ ((cs.map cmpToM).map cmpWireLen).sum :=
      reqRecv_le_sum (List.mem_map.2 ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, rfl⟩)
    have : c.key.length ≤ cmpWireLen (cmpToM c) := by simp only [cmpWireLen, cmpToM]; omega
    omega
theorem reqOpCOk_of_okM : ∀ c : ReqOpC, reqOpOkM c → (reqOpToM c).wireLen < grpcMsgMax → apply.reqOpCOk c
  | ⟨none, _⟩, h, _ => by simp only [reqOpOkM] at h
  | ⟨some (.range r), _⟩, _, hw => by
    simp only [reqOpToM, TxnOp.wireLen] at hw
    have := opWireLen_key (rangeReqToM r)
    have e : (rangeReqToM r).key = r.key := rfl
    rw [e] at this
    simp only [apply.reqOpCOk, apply.keyFits]; have := lt_of_lt_grpcMsgMax hw; omega
  | ⟨some (.put r), _⟩, _, hw => by
    simp only [reqOpToM] at hw
    have := putTxnOp_key_le (putReqToM r)
    have e : (putReqToM r).key = r.key := rfl
    rw [e] at this
    simp only [apply.reqOpCOk, apply.keyFits]; have := lt_of_lt_grpcMsgMax hw; omega
  | ⟨some (.delRange r), _⟩, _, hw => by
    simp only [reqOpToM, TxnOp.wireLen] at hw
    have := opWireLen_key (delRangeReqToM r)
    have e : (delRangeReqToM r).key = r.key := rfl
    rw [e] at this
    simp only [apply.reqOpCOk, apply.keyFits]; have := lt_of_lt_grpcMsgMax hw; omega
  | ⟨some (.txn t), _⟩, h, hw => by
    simp only [reqOpOkM] at h
    simp only [reqOpToM] at hw
    rw [TxnOp.wireLen_txn] at hw
    simp only [apply.reqOpCOk]
    exact txnReqCOk_of_okM t h (by unfold txnWireLen; omega)
theorem reqOpsCOk_of_okM : ∀ cs : List ReqOpC, reqOpsOkM cs →
    ((reqOpsToM cs).map TxnOp.wireLen).sum < grpcMsgMax → apply.reqOpsCOk cs
  | [], _, _ => by simp only [apply.reqOpsCOk]
  | c :: cs, h, hw => by
    simp only [reqOpsOkM] at h
    simp only [reqOpsToM, List.map_cons, List.sum_cons] at hw
    simp only [apply.reqOpsCOk]
    exact ⟨reqOpCOk_of_okM c h.1 (by omega), reqOpsCOk_of_okM cs h.2 (by omega)⟩
end

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **A received put is what `proto.Marshal` needs** (`putReqMarshalOk`): its unknown fields valid, its encoded size
below grpc's bound, hence below `reqSizeMax`. -/
theorem putReqRecvU_marshalOk (l : Loc) (o : OpFull) :
    putReqRecvU (GF := GF) l o ⊢ putReqMarshalOk l o := by
  unfold putReqRecvU
  simp only [pbPutReqC_roC]
  iintro ⟨%c, #H, %hc⟩
  obtain ⟨rfl, -, -, hsz⟩ := hc
  rw [show putReqToM c = apply.putOfC c from rfl]
  iapply putReqMarshalOk_of_roC l c (v3rpc.reqSize_of_grpc hsz) $$ H

/-- **A received delete is what `proto.Marshal` needs** (`delRangeReqMarshalOk`): as `putReqRecvU_marshalOk`, its hidden
cells in protobuf's invariant. -/
theorem delRangeReqRecvU_marshalOk (l : Loc) (o : OpFull) :
    delRangeReqRecvU (GF := GF) l o ⊢ delRangeReqMarshalOk l o := by
  unfold delRangeReqRecvU
  simp only [pbDelRangeReqC_roC]
  iintro ⟨%c, #H, -, %hc⟩
  obtain ⟨rfl, -, -, hsz⟩ := hc
  rw [show delRangeReqToM c = apply.delOfC c from rfl]
  iapply delRangeReqMarshalOk_of_roC l c (v3rpc.reqSize_of_grpc hsz) $$ H

/-- Two readings of a put's cells agree on its lease and `IgnoreLease`. -/
theorem putReqRoC_wireOk (q : Loc) (r : PutReqC) (o : OpFull) (h : txn.putWireOk o) :
    txn.putRequestIs (GF := GF) q o ∗ putReqRoC q r ⊢ ⌜txn.putWireOk (apply.putOfC r)⌝ := by
  unfold txn.putRequestIs putReqRoC putReqCells putReqFields
  iintro ⟨⟨-, %ks, %vs, %k, %v, %lease, %pk, %iv, %il, -, -, -, -, #H3, -, -, #H6, -, %Hop, -⟩,
    -, ⟨%s1, %s2, ⟨-, -, #F3, -, -, #F6⟩, -, -⟩, -, -⟩
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ H3 F3
  ihave %h6 := typedPointsto_agree_wand _ _ _ _ _ $$ H6 F6
  ipureintro
  subst Hop h3 h6
  exact h

mutual
/-- **A request operation's content keeps the wire fact of its checks' reading** (`reqOpIs`, over the same cells). -/
theorem reqOpRoC_wireOk (p : Loc) : ∀ (c : ReqOpC) (u : v3rpc.ReqOp),
    v3rpc.ReqOp.toTxnOp u = some (reqOpToM c) → u.wireOk →
    v3rpc.reqOpIs (GF := GF) p u ∗ reqOpRoC p c ⊢ ⌜(apply.reqOpOfC c).wireOk⌝
  | ⟨none, _⟩, _, _, _ => by
    iintro -; ipureintro
    simp only [apply.reqOpOfC, txn.TxnOpW.wireOk, txn.TxnOpW.opsWireOk, and_self]
  | ⟨some (.range _), _⟩, _, _, _ => by
    iintro -; ipureintro; simp only [apply.reqOpOfC, txn.TxnOpW.wireOk]
  | ⟨some (.delRange _), _⟩, _, _, _ => by
    iintro -; ipureintro; simp only [apply.reqOpOfC, txn.TxnOpW.wireOk]
  | ⟨some (.put r), _⟩, u, hu, hz => by
    cases u with
    | put o =>
      simp only [v3rpc.ReqOp.wireOk] at hz
      simp only [v3rpc.reqOpIs, reqOpRoC, reqOpURo, apply.reqOpOfC, txn.TxnOpW.wireOk]
      iintro ⟨#⟨-, %w, %q, #HR, #HW, #HQ⟩, -, ⟨%iv', #HR', %w', %q', %hiv', #HW', #HQ'⟩, -, -⟩
      ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
      subst h1
      obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) hiv'.1
      ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
      subst h2
      iapply putReqRoC_wireOk q r o hz
      iframe HQ HQ'
    | range o =>
      exfalso
      simp only [v3rpc.ReqOp.toTxnOp, reqOpToM, txn.putTxnOp, Option.some.injEq] at hu
      split at hu
      · cases hu
      · split at hu <;> cases hu
    | delete o =>
      exfalso
      simp only [v3rpc.ReqOp.toTxnOp, reqOpToM, txn.putTxnOp, Option.some.injEq] at hu
      split at hu
      · cases hu
      · split at hu <;> cases hu
    | txn cs ts es =>
      exfalso
      simp only [v3rpc.ReqOp.toTxnOp, reqOpToM] at hu
      split at hu
      · exact txn.putTxnOp_ne_txn _ _ _ _ (Option.some.inj hu).symm
      · cases hu
    | empty => simp only [v3rpc.ReqOp.toTxnOp, reduceCtorEq] at hu
  | ⟨some (.txn t), _⟩, u, hu, hz => by
    cases u with
    | txn cs ts es =>
      simp only [v3rpc.ReqOp.wireOk] at hz
      simp only [v3rpc.ReqOp.toTxnOp, reqOpToM] at hu
      split at hu
      · rename_i ts' es' h1 h2
        simp only [Option.some.injEq, TxnOp.txn.injEq] at hu
        obtain ⟨-, rfl, rfl⟩ := hu
        simp only [v3rpc.reqOpIs, reqOpRoC, reqOpURo, apply.reqOpOfC, txn.TxnOpW.wireOk]
        iintro ⟨#⟨-, %w, %q, #HR, #HW, %hq, %csl, %ssl, %fsl, %cps, %sps, %fps, #A1, #A2, #A3, #B1, #B2, #B3, #C1,
          #C2, #C3⟩, -, ⟨%iv', #HR', %w', %q', %hiv', #HW', #HQ'⟩, -, -⟩
        ihave %h1 := typedPointsto_agree_wand _ _ _ _ _ $$ HR HR'
        subst h1
        obtain ⟨-, rfl⟩ := mkOk_inj (sem := sem) hiv'.1
        ihave %h2 := typedPointsto_agree_wand _ _ _ _ _ $$ HW HW'
        subst h2
        iapply txnReqRoC_wireOk q t ts es h1 h2 hz
        iframe HQ'
        iexists ssl, fsl, sps, fps
        iframe B1 B2 B3 C1 C2 C3
      · cases hu
    | range o => simp only [v3rpc.ReqOp.toTxnOp, reqOpToM, Option.some.injEq, reduceCtorEq] at hu
    | delete o => simp only [v3rpc.ReqOp.toTxnOp, reqOpToM, Option.some.injEq, reduceCtorEq] at hu
    | put o =>
      exfalso
      simp only [v3rpc.ReqOp.toTxnOp, reqOpToM, Option.some.injEq] at hu
      exact txn.putTxnOp_ne_txn _ _ _ _ hu
    | empty => simp only [v3rpc.ReqOp.toTxnOp, reduceCtorEq] at hu
/-- `reqOpRoC_wireOk` of a transaction's branches. -/
theorem txnReqRoC_wireOk (q : Loc) : ∀ (t : TxnReqC) (ts es : List v3rpc.ReqOp),
    v3rpc.ReqOp.toTxnOps ts = some (txnReqToM t).thenOps → v3rpc.ReqOp.toTxnOps es = some (txnReqToM t).elseOps →
    v3rpc.ReqOp.opsWireOk ts ∧ v3rpc.ReqOp.opsWireOk es →
    (∃ (ssl fsl : GoSlice) (sps fps : List Loc),
      structFieldRef etcdserverpb.TxnRequest go!"Success" q ↦□ ssl ∗ ssl ↦*□ sps ∗ v3rpc.reqOpsIs sps ts ∗
      structFieldRef etcdserverpb.TxnRequest go!"Failure" q ↦□ fsl ∗ fsl ↦*□ fps ∗ v3rpc.reqOpsIs fps es) ∗
      txnReqRoC (GF := GF) q t ⊢ ⌜txn.TxnOpW.opsWireOk (apply.txnOfC t).thenOps ∧
        txn.TxnOpW.opsWireOk (apply.txnOfC t).elseOps⌝
  | .mk cs ss fs _, ts, es, h1, h2, hz => by
    simp only [txnReqToM] at h1 h2
    simp only [txnReqRoC, apply.txnOfC]
    iintro ⟨⟨%s2', %s3', %ps2', %ps3', #B1', #B2', #B3', #C1', #C2', #C3'⟩,
      ⟨-, ⟨-, ⟨%s2, %ps2, #B1, #B2, #B3⟩, ⟨%s3, %ps3, #C1, #C2, #C3⟩⟩, -, -⟩⟩
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ B1 B1'
    ihave %e3 := typedPointsto_agree_wand _ _ _ _ _ $$ C1 C1'
    subst e2 e3
    ihave %e2 := ownSlice_agree _ _ _ _ _ $$ B2 B2'
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ C2 C2'
    subst e2 e3
    ihave %w1 := reqOpsRoC_wireOk ps2 ss ts h1 hz.1 $$ [$B3' $B3]
    ihave %w2 := reqOpsRoC_wireOk ps3 fs es h2 hz.2 $$ [$C3' $C3]
    ipureintro; exact ⟨w1, w2⟩
/-- `reqOpRoC_wireOk` of operations, in order. -/
theorem reqOpsRoC_wireOk : ∀ (ps : List Loc) (cs : List ReqOpC) (us : List v3rpc.ReqOp),
    v3rpc.ReqOp.toTxnOps us = some (reqOpsToM cs) → v3rpc.ReqOp.opsWireOk us →
    v3rpc.reqOpsIs (GF := GF) ps us ∗ reqOpsRoC ps cs ⊢ ⌜txn.TxnOpW.opsWireOk (apply.reqOpsOfC cs)⌝
  | _, [], _, _, _ => by
    iintro -; ipureintro; simp only [apply.reqOpsOfC, txn.TxnOpW.opsWireOk]
  | [], _ :: _, _, _, _ => by simp only [reqOpsRoC]; iintro ⟨-, %h⟩; exact h.elim
  | p :: ps, c :: cs, us, hu, hz => by
    cases us with
    | nil => simp only [v3rpc.ReqOp.toTxnOps, reqOpsToM, Option.some.injEq, reduceCtorEq] at hu
    | cons u us =>
      simp only [v3rpc.ReqOp.toTxnOps, reqOpsToM] at hu
      simp only [v3rpc.ReqOp.opsWireOk] at hz
      split at hu
      · rename_i a b h1 h2
        simp only [Option.some.injEq, List.cons.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        rw [v3rpc.reqOpsIs.eq_2]
        simp only [reqOpsRoC, apply.reqOpsOfC, txn.TxnOpW.opsWireOk]
        iintro ⟨⟨#A, #B⟩, #A', #B'⟩
        ihave %w1 := reqOpRoC_wireOk p c u h1 hz.1 $$ [$A $A']
        ihave %w2 := reqOpsRoC_wireOk ps cs us h2 hz.2 $$ [$B $B']
        ipureintro; exact ⟨w1, w2⟩
      · cases hu
end

/-- **A received transaction request is what `proto.Marshal` needs** (`v3rpc.txnReqHidden`), at the checks' reading
of its operations. -/
theorem txnReqRecvU_hidden (r : Loc) (t : TxnModel) (ts es : List v3rpc.ReqOp)
    (hm : v3rpc.txnModelOf t.cmps ts es = some t) :
    txnReqRecvU (GF := GF) r t ∗ v3rpc.txnReqIsU r t.cmps ts es ⊢ v3rpc.txnReqHidden r t.cmps ts es := by
  unfold txnReqRecvU v3rpc.txnReqHidden
  simp only [pbTxnReqC_roC]
  iintro ⟨⟨%c, #H, -, %hc⟩, #HU⟩
  obtain ⟨hct, hok, hw, -, -, hsz⟩ := hc
  have hcok : apply.txnReqCOk c := txnReqCOk_of_okM c hok (by rw [hct]; exact hw)
  have hmod : (apply.txnOfC c).toModel = t := by rw [txnOfC_toModel, hct]
  have hts : v3rpc.ReqOp.toTxnOps ts = some (txnReqToM c).thenOps ∧
      v3rpc.ReqOp.toTxnOps es = some (txnReqToM c).elseOps := by
    rw [hct]
    unfold v3rpc.txnModelOf at hm
    split at hm
    · rename_i a b h1 h2
      have := Option.some.inj hm
      exact ⟨by rw [h1, ← this], by rw [h2, ← this]⟩
    · cases hm
  iexists c
  isplitr
  · iexact H
  by_cases hz : v3rpc.ReqOp.opsWireOk ts ∧ v3rpc.ReqOp.opsWireOk es
  · ihave #HI := v3rpc.txnReqIsU_base r t.cmps ts es $$ HU
    iunfold v3rpc.txnReqIs at HI
    icases HI with ⟨-, %csl, %ssl, %fsl, %cps, %sps, %fps, -, -, -, #B1, #B2, #B3, #C1, #C2, #C3⟩
    ihave %hwire := txnReqRoC_wireOk r c ts es hts.1 hts.2 hz $$ [$H]
    · iexists ssl, fsl, sps, fps
      iframe B1 B2 B3 C1 C2 C3
    ipureintro
    refine ⟨?_, v3rpc.reqSize_of_grpc hsz⟩
    intro t' ht' _
    rw [hm] at ht'
    obtain rfl := Option.some.inj ht'
    exact ⟨hcok, hmod, hwire⟩
  · ipureintro
    refine ⟨?_, v3rpc.reqSize_of_grpc hsz⟩
    intro t' _ hz'
    exact absurd hz' hz

/-- **A received lease-grant request is the server's** (`EtcdServer.LeaseGrant`'s, owned). -/
theorem leaseGrantReqRecvOwnU_own (l : Loc) (m : w64 × w64) :
    leaseGrantReqRecvOwnU (GF := GF) l m ⊢ leaseGrantReqOwn l m.1 m.2 := by
  unfold leaseGrantReqRecvOwnU leaseGrantReqOwn
  simp only [pbLeaseGrantReqO_ownC_eq]
  iintro ⟨%c, H, %h⟩
  obtain ⟨rfl, -, hsz⟩ := h
  iexists c
  iframe H
  ipureintro; exact ⟨rfl, rfl, v3rpc.reqSize_of_grpc hsz⟩

/-- **A received lease-revoke request is the server's** (`EtcdServer.LeaseRevoke`'s, frozen). -/
theorem leaseRevokeReqRecvU_ro (l : Loc) (m : w64) :
    leaseRevokeReqRecvU (GF := GF) l m ⊢ leaseRevokeReqRO l m := by
  unfold leaseRevokeReqRecvU leaseRevokeReqRO
  simp only [pbLeaseRevokeReqC_roC]
  iintro ⟨%c, #H, %h⟩
  iexists c
  iframe H
  ipureintro; exact ⟨h.1, v3rpc.reqSize_of_grpc h.2.2⟩

/-- **A received compaction request is owned as the codec's message.** -/
theorem compactReqRecvOwnU_own (l : Loc) (o : CompactReqM) :
    compactReqRecvOwnU (GF := GF) l o ⊢ ∃ c : CompactReqC, compactReqOwnC l c ∗
      ⌜compactReqToM c = o ∧ c.uf = [] ∧ compactReqSize c < grpcMsgMax⌝ := by
  unfold compactReqRecvOwnU
  simp only [pbCompactReqO_ownC_eq]
  exact .rfl

end defs

end EtcdGrove
end Perennial
