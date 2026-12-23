/-
The joint proof of `checkRequestOp` and `checkTxnRequest` (mutually recursive over nested
transactions: Löb induction, as the apply package's `checkTxnPermission`), and the request
predicates' lemmas (`reqOpsIs_requestOpsIs`, `txnReqIs_txnRequestIs`: the txn package's
predicates of a request whose operations are all non-empty, for the server's request path).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.checkRequestOp
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.checkTxnRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.checkRangeRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.checkPutRequest
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.checkDeleteRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RecvLimit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrDepth

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

/-! ## Pure -/

theorem v3rpc.opsCheck_nil (n : Int) : v3rpc.opsCheck n [] = none := by
  simp [v3rpc.opsCheck]

theorem v3rpc.opsCheck_cons (n : Int) (u : v3rpc.ReqOp) (us : List v3rpc.ReqOp) :
    v3rpc.opsCheck n (u :: us) =
      match v3rpc.opCheck n u with
      | some e => some e
      | none => v3rpc.opsCheck n us := by
  cases h : v3rpc.opCheck n u <;> simp [v3rpc.opsCheck, h]

theorem v3rpc.opsCheck_append (n : Int) :
    ∀ (xs ys : List v3rpc.ReqOp), v3rpc.opsCheck n (xs ++ ys) =
      match v3rpc.opsCheck n xs with
      | some e => some e
      | none => v3rpc.opsCheck n ys
  | [], ys => by simp [v3rpc.opsCheck_nil]
  | x :: xs, ys => by
    rw [List.cons_append, v3rpc.opsCheck_cons, v3rpc.opsCheck_cons]
    cases v3rpc.opCheck n x with
    | some e => rfl
    | none => exact v3rpc.opsCheck_append n xs ys

/-- The first `i + 1` operations' check, from the first `i`'s and the `i`-th's. -/
theorem v3rpc.opsCheck_take_succ (n : Int) (us : List v3rpc.ReqOp) (i : Nat) (u : v3rpc.ReqOp)
    (h : us[i]? = some u) :
    v3rpc.opsCheck n (us.take (i + 1)) =
      match v3rpc.opsCheck n (us.take i) with
      | some e => some e
      | none => v3rpc.opCheck n u := by
  rw [List.take_add_one, h]
  simp only [Option.toList_some]
  rw [v3rpc.opsCheck_append]
  cases v3rpc.opsCheck n (us.take i) with
  | some e => rfl
  | none =>
    rw [v3rpc.opsCheck_cons, v3rpc.opsCheck_nil]
    cases v3rpc.opCheck n u <;> rfl

theorem v3rpc.txnCheck_eq (n : Int) (cs : List CmpModel) (ts es : List v3rpc.ReqOp) :
    v3rpc.txnCheck n cs ts es =
      if n < v3rpc.txnWidth cs ts es then some .tooManyOps
      else if cs.any (fun c => decide (c.key = [])) then some .emptyKey
      else match v3rpc.opsCheck (n - v3rpc.txnWidth cs ts es) ts with
        | some e => some e
        | none => v3rpc.opsCheck (n - v3rpc.txnWidth cs ts es) es := by
  unfold v3rpc.txnCheck
  rw [v3rpc.opCheck]
  cases v3rpc.opsCheck (n - v3rpc.txnWidth cs ts es) ts <;> rfl

/-! ## The depth of a checked transaction (2026-10-31, `notes/irr-depth.md`) -/

theorem v3rpc.msgDepth_putTxnOp (o : OpFull) : (txn.putTxnOp o).msgDepth = 2 := by
  unfold txn.putTxnOp; split <;> (try split) <;> simp [TxnOp.msgDepth]

mutual
/-- A checked operation at budget `m ≥ 0` is at most `2m + 2` messages deep (its `RequestOp`
counted). -/
theorem v3rpc.opCheck_msgDepth : ∀ (m : Int) (u : v3rpc.ReqOp) (o : TxnOp), 0 ≤ m →
    v3rpc.opCheck m u = none → u.toTxnOp = some o → (o.msgDepth : Int) ≤ 2 * m + 2
  | _, .range _, o, hm, _, ho => by
    simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at ho; subst ho
    simp only [TxnOp.msgDepth]; omega
  | _, .put _, o, hm, _, ho => by
    simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at ho; subst ho
    rw [v3rpc.msgDepth_putTxnOp]; omega
  | _, .delete _, o, hm, _, ho => by
    simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at ho; subst ho
    simp only [TxnOp.msgDepth]; omega
  | m, .txn cs ts es, o, hm, h, ho => by
    simp only [v3rpc.opCheck] at h
    split at h
    · simp at h
    rename_i hw
    split at h
    · simp at h
    rename_i hc
    split at h
    · simp at h
    rename_i hts
    simp only [v3rpc.ReqOp.toTxnOp] at ho
    split at ho
    · rename_i ts' es' h1 h2
      simp only [Option.some.injEq] at ho; subst ho
      by_cases hw0 : v3rpc.txnWidth cs ts es = 0
      · have hcs : cs = [] := by
          unfold v3rpc.txnWidth at hw0; exact List.eq_nil_of_length_eq_zero (by omega)
        have hts0 : ts = [] := by
          unfold v3rpc.txnWidth at hw0; exact List.eq_nil_of_length_eq_zero (by omega)
        have hes0 : es = [] := by
          unfold v3rpc.txnWidth at hw0; exact List.eq_nil_of_length_eq_zero (by omega)
        subst hcs hts0 hes0
        simp only [v3rpc.ReqOp.toTxnOps, Option.some.injEq] at h1 h2
        subst h1 h2
        simp [TxnOp.msgDepth, apply.depthMax]; omega
      · have hm' : 0 ≤ m - v3rpc.txnWidth cs ts es := by omega
        have hb : ∀ (os : List TxnOp),
            (∀ o ∈ os, (o.msgDepth : Int) ≤ 2 * (m - v3rpc.txnWidth cs ts es) + 2) →
            apply.depthMax (os.map TxnOp.msgDepth) ≤ (2 * m).toNat := by
          intro os hos
          apply apply.depthMax_le
          intro d hd
          obtain ⟨o', ho'm, rfl⟩ := List.mem_map.1 hd
          have := hos o' ho'm
          omega
        have hT := hb ts' (v3rpc.opsCheck_msgDepth _ ts ts' hm' hts h1)
        have hE := hb es' (v3rpc.opsCheck_msgDepth _ es es' hm' h h2)
        have hC : (if cs = [] then 0 else 1) ≤ (2 * m).toNat := by
          split
          · omega
          · rename_i hne
            have : cs.length ≠ 0 := fun h0 => hne (List.eq_nil_of_length_eq_zero h0)
            unfold v3rpc.txnWidth at hw; omega
        have hmax := Nat.max_le.2 ⟨hC, Nat.max_le.2 ⟨hT, hE⟩⟩
        simp only [TxnOp.msgDepth]
        omega
    · cases ho
  | _, .empty, _, _, h, _ => by simp [v3rpc.opCheck] at h

/-- Every operation of checked operations at budget `m ≥ 0` is at most `2m + 2` deep. -/
theorem v3rpc.opsCheck_msgDepth : ∀ (m : Int) (us : List v3rpc.ReqOp) (os : List TxnOp), 0 ≤ m →
    v3rpc.opsCheck m us = none → v3rpc.ReqOp.toTxnOps us = some os →
    ∀ o ∈ os, (o.msgDepth : Int) ≤ 2 * m + 2
  | _, [], os, _, _, ho => by
    simp only [v3rpc.ReqOp.toTxnOps, Option.some.injEq] at ho; subst ho; simp
  | m, u :: us, os, hm, h, ho => by
    simp only [v3rpc.opsCheck] at h
    split at h
    · simp at h
    rename_i hu
    simp only [v3rpc.ReqOp.toTxnOps] at ho
    split at ho
    · rename_i t ts h1 h2
      simp only [Option.some.injEq] at ho; subst ho
      intro o' ho'
      rcases List.mem_cons.1 ho' with he | he
      · subst he; exact v3rpc.opCheck_msgDepth m u o' hm hu h1
      · exact v3rpc.opsCheck_msgDepth m us ts hm h h2 o' he
    · cases ho
end

/-- **A transaction `checkTxnRequest` accepts at budget `n` is at most `2n + 1` messages deep.** -/
theorem v3rpc.txnCheck_msgDepth {n : Int} {cs : List CmpModel} {ts es : List v3rpc.ReqOp}
    {ts' es' : List TxnOp} (h : v3rpc.txnCheck n cs ts es = none)
    (hts : v3rpc.ReqOp.toTxnOps ts = some ts') (hes : v3rpc.ReqOp.toTxnOps es = some es') :
    (TxnModel.msgDepth { cmps := cs, thenOps := ts', elseOps := es' } : Int) ≤ 2 * n + 1 := by
  have hn : 0 ≤ n := by
    unfold v3rpc.txnCheck v3rpc.opCheck at h
    split at h
    · simp at h
    · omega
  have hop := v3rpc.opCheck_msgDepth n (.txn cs ts es) (.txn cs ts' es') hn h
    (by simp [v3rpc.ReqOp.toTxnOp, hts, hes])
  simp only [TxnOp.msgDepth] at hop
  simp only [TxnModel.msgDepth]
  omega

/-- **A transaction checked at a budget within `maxTxnOpsOk` fits protobuf's recursion limit**
(its `InternalRaftRequest` decodes at apply). -/
theorem v3rpc.txnDepthOk_of_check {n : Int} {cs : List CmpModel} {ts es : List v3rpc.ReqOp}
    {ts' es' : List TxnOp} (h : v3rpc.txnCheck n cs ts es = none) (hn : v3rpc.maxTxnOpsOk n)
    (hts : v3rpc.ReqOp.toTxnOps ts = some ts') (hes : v3rpc.ReqOp.toTxnOps es = some es') :
    apply.txnDepthOk { cmps := cs, thenOps := ts', elseOps := es' } := by
  have := v3rpc.txnCheck_msgDepth h hts hes
  unfold v3rpc.maxTxnOpsOk at hn
  unfold apply.txnDepthOk apply.protoRecursionLimit
  omega

/-- The model of a transaction checked at a budget within `maxTxnOpsOk` fits protobuf's recursion
limit (`kvTxnOk`'s depth conjunct). -/
theorem v3rpc.txnModelDepthOk_of_check {n : Int} {cs : List CmpModel} {ts es : List v3rpc.ReqOp}
    (h : v3rpc.txnCheck n cs ts es = none) (hn : v3rpc.maxTxnOpsOk n) :
    ∀ t, v3rpc.txnModelOf cs ts es = some t → apply.txnDepthOk t := by
  intro t ht
  unfold v3rpc.txnModelOf at ht
  split at ht
  · rename_i ts' es' h1 h2
    simp only [Option.some.injEq] at ht; subst ht
    exact v3rpc.txnDepthOk_of_check h hn h1 h2
  · cases ht

/-! ## The wire fact of a checked request (kvscw P5, #84, 2026-12-06) -/

mutual
/-- **A request operation the gRPC layer's check passes is `wireOk`** (`checkPutRequest`'s
`ErrGRPCLeaseProvided`, at every depth through `checkTxnRequest`). -/
theorem v3rpc.opCheck_wireOk : ∀ (n : Int) (u : v3rpc.ReqOp), v3rpc.opCheck n u = none → u.wireOk
  | _, .range _, _ => trivial
  | _, .put o, h => by
    simp only [v3rpc.opCheck, v3rpc.putCheck] at h
    simp only [v3rpc.ReqOp.wireOk, txn.putWireOk]
    intro hl
    by_cases hne : o.leaseID = W64 0
    · exact hne
    · exfalso
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      · rename_i h3; exact h3 ⟨hl, hne⟩
  | _, .delete _, _ => trivial
  | n, .txn cs ts es, h => by
    simp only [v3rpc.opCheck] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i ht
      exact ⟨v3rpc.opsCheck_wireOk _ ts ht, v3rpc.opsCheck_wireOk _ es h⟩
  | _, .empty, _ => trivial

theorem v3rpc.opsCheck_wireOk : ∀ (n : Int) (us : List v3rpc.ReqOp), v3rpc.opsCheck n us = none →
    v3rpc.ReqOp.opsWireOk us
  | _, [], _ => trivial
  | n, u :: us, h => by
    simp only [v3rpc.opsCheck] at h
    split at h
    · cases h
    · rename_i hu
      exact ⟨v3rpc.opCheck_wireOk n u hu, v3rpc.opsCheck_wireOk n us h⟩
end

/-- **A transaction the gRPC layer's check passes has its operations `wireOk`.** -/
theorem v3rpc.txnCheck_wireOk (n : Int) (cs : List CmpModel) (ts es : List v3rpc.ReqOp)
    (h : v3rpc.txnCheck n cs ts es = none) : v3rpc.ReqOp.opsWireOk ts ∧ v3rpc.ReqOp.opsWireOk es :=
  v3rpc.opCheck_wireOk n (.txn cs ts es) h

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-! ## The request predicates -/

theorem v3rpc.reqOpsIs_length :
    ∀ (ps : List Loc) (us : List v3rpc.ReqOp),
      v3rpc.reqOpsIs (GF := GF) ps us ⊢ ⌜ps.length = us.length⌝
  | [], [] => by iintro -; ipureintro; rfl
  | [], _ :: _ => by unfold v3rpc.reqOpsIs; iintro H; iexfalso; iexact H
  | _ :: _, [] => by unfold v3rpc.reqOpsIs; iintro H; iexfalso; iexact H
  | p :: ps, u :: us => by
    unfold v3rpc.reqOpsIs
    iintro ⟨-, H⟩
    ihave %h := v3rpc.reqOpsIs_length ps us $$ H
    ipureintro; simp [h]

theorem v3rpc.reqOpsIs_elem :
    ∀ (ps : List Loc) (us : List v3rpc.ReqOp) (i : Nat) (p : Loc), ps[i]? = some p →
      v3rpc.reqOpsIs (GF := GF) ps us ⊢ ∃ u, ⌜us[i]? = some u⌝ ∗ v3rpc.reqOpIs p u
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, _ => by unfold v3rpc.reqOpsIs; iintro H; iexfalso; iexact H
  | q :: ps, u :: us, 0, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    unfold v3rpc.reqOpsIs
    iintro ⟨H, -⟩
    iexists u
    iframe H
    ipureintro; rfl
  | q :: ps, u :: us, i + 1, p, h => by
    simp only [List.getElem?_cons_succ] at h
    unfold v3rpc.reqOpsIs
    iintro ⟨-, H⟩
    simp only [List.getElem?_cons_succ]
    iapply v3rpc.reqOpsIs_elem ps us i p h $$ H

/-! ## The txn package's request predicates, of requests with no empty operation -/

mutual
/-- A checked operation that is not empty (`toTxnOp` is `some`) denotes, in the txn package's
terms (`txn.requestOpIs`), its transaction model (a put through `putTxnOp`). -/
theorem v3rpc.reqOpIs_requestOpIs : ∀ (u : v3rpc.ReqOp) (p : Loc) (t : TxnOp),
    v3rpc.ReqOp.toTxnOp u = some t → u.wireOk → v3rpc.reqOpIs (GF := GF) p u ⊢ txn.requestOpIs p t
  | .range o, p, t, h, _ => by
    simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at h
    subst h
    unfold v3rpc.reqOpIs txn.requestOpIs
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, #Hr⟩
    imodintro
    isplitr
    · ipureintro; exact Hpn
    iexists _, w, r, o
    iframe HR
    ileft
    iframe Hw Hr
    ipureintro; exact ⟨rfl, rfl⟩
  | .put o, p, t, h, hz => by
    simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at h
    subst h
    have hnt : ∀ cs ts es, txn.putTxnOp o ≠ .txn cs ts es := by
      intro cs ts es; unfold txn.putTxnOp; split <;> (try split) <;> simp
    unfold v3rpc.reqOpIs
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, #Hr⟩
    ihave #H : iprop(□ (⌜p ≠ null⌝ ∗ ∃ (u : GoInterface) (w r : Loc) (o' : OpFull),
      structFieldRef etcdserverpb.RequestOp go!"Request" p ↦□ u ∗
      ((⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestRange.ty) #w ∧
          txn.putTxnOp o = .get o'⌝ ∗
        structFieldRef etcdserverpb.RequestOp_RequestRange go!"RequestRange" w ↦□ r ∗
        txn.rangeRequestIs r o') ∨
       (⌜u = interface.mkOk (go.GoType.PointerType etcdserverpb.RequestOp_RequestPut.ty) #w ∧
          txn.putTxnOp o = txn.putTxnOp o'⌝ ∗
        structFieldRef etcdserverpb.RequestOp_RequestPut go!"RequestPut" w ↦□ r ∗
        txn.putRequestIs r o' ∗ ⌜txn.putWireOk o'⌝) ∨
       (⌜u = interface.mkOk
            (go.GoType.PointerType etcdserverpb.RequestOp_RequestDeleteRange.ty) #w ∧
          txn.putTxnOp o = .delete o'⌝ ∗
        structFieldRef etcdserverpb.RequestOp_RequestDeleteRange go!"RequestDeleteRange" w ↦□ r ∗
        txn.deleteRangeRequestIs r o')))) $$ []
    · imodintro
      isplitr
      · ipureintro; exact Hpn
      iexists _, w, r, o
      iframe HR
      iright; ileft
      iframe Hw Hr
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      · ipureintro; exact hz
    generalize hpt : txn.putTxnOp o = pt
    cases pt with
    | txn cs ts es => exact absurd hpt (hnt cs ts es)
    | _ => unfold txn.requestOpIs; iexact H
  | .delete o, p, t, h, _ => by
    simp only [v3rpc.ReqOp.toTxnOp, Option.some.injEq] at h
    subst h
    unfold v3rpc.reqOpIs txn.requestOpIs
    iintro #⟨%Hpn, %w, %r, #HR, #Hw, #Hr⟩
    imodintro
    isplitr
    · ipureintro; exact Hpn
    iexists _, w, r, o
    iframe HR
    iright; iright
    iframe Hw Hr
    ipureintro; exact ⟨rfl, rfl⟩
  | .txn cs ts es, p, t, h, hz => by
    simp only [v3rpc.ReqOp.toTxnOp] at h
    cases hts : v3rpc.ReqOp.toTxnOps ts with
    | none => simp [hts] at h
    | some ts' =>
      cases hes : v3rpc.ReqOp.toTxnOps es with
      | none => simp [hts, hes] at h
      | some es' =>
        simp only [hts, hes, Option.some.injEq] at h
        subst h
        unfold v3rpc.reqOpIs txn.requestOpIs
        iintro #⟨%Hpn, %w, %r, #HR, #Hw, %Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs,
          #Hcm, #Hs, #Hss, #Hsm, #Hf, #Hfs, #Hfm⟩
        ihave #Hsm' := v3rpc.reqOpsIs_requestOpsIs ts sps ts' hts hz.1 $$ Hsm
        ihave #Hfm' := v3rpc.reqOpsIs_requestOpsIs es fps es' hes hz.2 $$ Hfm
        imodintro
        isplitr
        · ipureintro; exact Hpn
        iexists w, r
        iframe HR Hw
        isplitr
        · ipureintro; exact Hrn
        iexists csl, ssl, fsl, cps, sps, fps
        iframe #
  | .empty, p, t, h, _ => by simp [v3rpc.ReqOp.toTxnOp] at h

/-- Checked operations none of which is empty denote, in the txn package's terms, their
transaction models. -/
theorem v3rpc.reqOpsIs_requestOpsIs : ∀ (us : List v3rpc.ReqOp) (ps : List Loc) (ts : List TxnOp),
    v3rpc.ReqOp.toTxnOps us = some ts → v3rpc.ReqOp.opsWireOk us →
      v3rpc.reqOpsIs (GF := GF) ps us ⊢ txn.requestOpsIs ps ts
  | [], ps, ts, h, _ => by
    simp only [v3rpc.ReqOp.toTxnOps, Option.some.injEq] at h
    subst h
    cases ps with
    | nil => unfold v3rpc.reqOpsIs txn.requestOpsIs; iintro -; itrivial
    | cons _ _ => unfold v3rpc.reqOpsIs; iintro H; iexfalso; iexact H
  | u :: us, ps, ts, h, hz => by
    simp only [v3rpc.ReqOp.toTxnOps] at h
    cases hu : v3rpc.ReqOp.toTxnOp u with
    | none => simp [hu] at h
    | some t =>
      cases hus : v3rpc.ReqOp.toTxnOps us with
      | none => simp [hu, hus] at h
      | some ts' =>
        simp only [hu, hus, Option.some.injEq] at h
        subst h
        cases ps with
        | nil => unfold v3rpc.reqOpsIs; iintro H; iexfalso; iexact H
        | cons p ps =>
          unfold v3rpc.reqOpsIs txn.requestOpsIs
          iintro ⟨H, Hs⟩
          isplitl [H]
          · iapply v3rpc.reqOpIs_requestOpIs u p t hu hz.1 $$ H
          · iapply v3rpc.reqOpsIs_requestOpsIs us ps ts' hus hz.2 $$ Hs
end

/-- **A checked transaction request with no empty operation, in the txn package's terms**
(`txn.txnRequestIs` of its transaction model), its puts `wireOk` (kvscw P5: `txnCheck_wireOk` of a
request the check passed). -/
theorem v3rpc.txnReqIs_txnRequestIs (r : Loc) (cs : List CmpModel) (ts es : List v3rpc.ReqOp)
    (ts' es' : List TxnOp) (hts : v3rpc.ReqOp.toTxnOps ts = some ts')
    (hes : v3rpc.ReqOp.toTxnOps es = some es')
    (hz : v3rpc.ReqOp.opsWireOk ts ∧ v3rpc.ReqOp.opsWireOk es) :
    v3rpc.txnReqIs (GF := GF) r cs ts es ⊢
      txn.txnRequestIs r { cmps := cs, thenOps := ts', elseOps := es' } := by
  unfold v3rpc.txnReqIs txn.txnRequestIs txn.txnFieldsIs
  iintro ⟨%Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm, #Hs, #Hss, #Hsm, #Hf, #Hfs,
    #Hfm⟩
  ihave #Hsm' := v3rpc.reqOpsIs_requestOpsIs ts sps ts' hts hz.1 $$ Hsm
  ihave #Hfm' := v3rpc.reqOpsIs_requestOpsIs es fps es' hes hz.2 $$ Hfm
  isplitr
  · ipureintro; exact Hrn
  iexists csl, ssl, fsl, cps, sps, fps
  iframe #

/-- `txnReqIs_txnRequestIs` with the unknown fields at every level. -/
theorem v3rpc.txnReqIsU_txnRequestIsU (r : Loc) (cs : List CmpModel) (ts es : List v3rpc.ReqOp)
    (ts' es' : List TxnOp) (hts : v3rpc.ReqOp.toTxnOps ts = some ts')
    (hes : v3rpc.ReqOp.toTxnOps es = some es')
    (hz : v3rpc.ReqOp.opsWireOk ts ∧ v3rpc.ReqOp.opsWireOk es) :
    v3rpc.txnReqIsU (GF := GF) r cs ts es ⊢
      txn.txnRequestIsU r { cmps := cs, thenOps := ts', elseOps := es' } := by
  unfold v3rpc.txnReqIsU txn.txnRequestIsU
  iintro ⟨#H, #Hu⟩
  isplitr
  · iapply v3rpc.txnReqIs_txnRequestIs r cs ts es ts' es' hts hes hz $$ H
  · iexact Hu

/-- **A checked transaction request is the server's frozen request** (`EtcdServer.Txn`'s premise): its fields, and
the codec's message at a content of the same transaction. -/
theorem v3rpc.txnReqHidden_frozen (r : Loc) (cs : List CmpModel) (ts es : List v3rpc.ReqOp)
    (ts' es' : List TxnOp) (hts : v3rpc.ReqOp.toTxnOps ts = some ts')
    (hes : v3rpc.ReqOp.toTxnOps es = some es')
    (hz : v3rpc.ReqOp.opsWireOk ts ∧ v3rpc.ReqOp.opsWireOk es) :
    v3rpc.txnReqIsU (GF := GF) r cs ts es ∗ v3rpc.txnReqHidden r cs ts es ⊢
      txnReqFrozen r { cmps := cs, thenOps := ts', elseOps := es' } := by
  unfold v3rpc.txnReqHidden txnReqFrozen
  iintro ⟨#H, %c, #Hc, %hc⟩
  isplitr
  · iapply v3rpc.txnReqIsU_txnRequestIsU r cs ts es ts' es' hts hes hz $$ H
  iexists c
  isplitr
  · iexact Hc
  ipureintro
  exact ⟨hc.1 _ (by unfold v3rpc.txnModelOf; rw [hts, hes]) hz, hc.2⟩

/-- `checkTxnRequest`'s triple, as a hypothesis (the Löb induction's). -/
def v3rpc.txnChkT : IProp GF :=
  iprop(□ ∀ (r : Loc) (cs : List CmpModel) (ts es : List v3rpc.ReqOp) (n : w64)
      (Φ : val → IProp GF),
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.txnReqIs r cs ts es -∗
    (▷ ∀ err : GoInterface, v3rpc.checkRes (v3rpc.txnCheck (sint.Z n) cs ts es) err -∗ Φ #err) -∗
    WP (App (App (Val (@! v3rpc.checkTxnRequest)) (Val #r)) (Val #n)) {{ Φ }})

instance v3rpc.txnChkT_persistent : Persistent (v3rpc.txnChkT (GF := GF)) := by
  unfold v3rpc.txnChkT; infer_instance

/-- **`checkRequestOp`, over `checkTxnRequest`'s triple** (`txnChkT`). -/
theorem v3rpc.checkRequestOp_of
    (hRange : v3rpc.checkRangeRequest.spec (GF := GF) (hG := hG))
    (hPut : v3rpc.checkPutRequest.spec (GF := GF) (hG := hG))
    (hDel : v3rpc.checkDeleteRequest.spec (GF := GF) (hG := hG)) :
  ∀ (p : Loc) (u : v3rpc.ReqOp) (n : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.reqOpIs p u ∗ v3rpc.txnChkT }}
    (App (App (Val (@! v3rpc.checkRequestOp)) (Val #p)) (Val #n))
  {{ (err : GoInterface), RET #err; v3rpc.checkRes (v3rpc.opCheck (sint.Z n) u) err }} := by
  intro p u n
  wp_start as ⟨#Hp, #IH⟩
  cases u with
  | range o =>
    iunfold v3rpc.reqOpIs at Hp
    icases Hp with ⟨%Hpn, %w, %r, #HR, #Hw, #Hr⟩
    wp_auto
    wp_bind (App (Val (@! v3rpc.checkRangeRequest)) (Val #r))
    iapply (hRange r DFrac.discard o) $$ [Hr]
    · iframe #; iapply (txn.rangeRequestIs_at r o).mp $$ Hr
    iintro %err
    inext
    iintro ⟨Herr, -⟩
    wp_auto
    iapply HΦ
    rw [show v3rpc.opCheck (sint.Z n) (.range o) = v3rpc.rangeCheck o by simp [v3rpc.opCheck]]
    iexact Herr
  | put o =>
    iunfold v3rpc.reqOpIs at Hp
    icases Hp with ⟨%Hpn, %w, %r, #HR, #Hw, #Hr⟩
    wp_auto
    wp_bind (App (Val (@! v3rpc.checkPutRequest)) (Val #r))
    iapply (hPut r o) $$ [$Hpkg $Hr]
    iintro %err
    inext
    iintro Herr
    wp_auto
    iapply HΦ
    rw [show v3rpc.opCheck (sint.Z n) (.put o) = v3rpc.putCheck o by simp [v3rpc.opCheck]]
    iexact Herr
  | delete o =>
    iunfold v3rpc.reqOpIs at Hp
    icases Hp with ⟨%Hpn, %w, %r, #HR, #Hw, #Hr⟩
    wp_auto
    wp_bind (App (Val (@! v3rpc.checkDeleteRequest)) (Val #r))
    iapply (hDel r o) $$ [$Hpkg $Hr]
    iintro %err
    inext
    iintro Herr
    wp_auto
    iapply HΦ
    rw [show v3rpc.opCheck (sint.Z n) (.delete o) = v3rpc.deleteCheck o by simp [v3rpc.opCheck]]
    iexact Herr
  | txn cs ts es =>
    iunfold v3rpc.reqOpIs at Hp
    icases Hp with ⟨%Hpn, %w, %r, #HR, #Hw, %Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs,
      #Hcm, #Hs, #Hss, #Hsm, #Hf, #Hfs, #Hfm⟩
    ihave #Ht : v3rpc.txnReqIs r cs ts es $$ []
    · iunfold v3rpc.txnReqIs
      isplitr
      · ipureintro; exact Hrn
      iexists csl, ssl, fsl, cps, sps, fps
      iframe #
    wp_auto
    wp_bind (App (App (Val (@! v3rpc.checkTxnRequest)) (Val #r)) (Val #n))
    iunfold v3rpc.txnChkT at IH
    iapply IH $$ %r %cs %ts %es %n %_ [$Hpkg $Ht]
    inext
    iintro %err Herr
    wp_auto
    iapply HΦ
    rw [show v3rpc.opCheck (sint.Z n) (.txn cs ts es) = v3rpc.txnCheck (sint.Z n) cs ts es from rfl]
    iexact Herr
  | empty =>
    iunfold v3rpc.reqOpIs at Hp
    icases Hp with ⟨%Hpn, #HR⟩
    ihave Hinit : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hinit with ⟨-, ⟨-, -, -, -, -, -, #HeN⟩, -, -⟩
    iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.errVarSet at HeN
    icases HeN with ⟨%eN, #HeN, #SeN⟩
    wp_auto
    iapply HΦ
    simp only [v3rpc.opCheck, v3rpc.checkRes, txn.errVarIs, v3rpc.CheckErr.var]
    iexists eN; iframe HeN; itrivial

/-- **`checkTxnRequest`, by Löb induction** (its nested transactions through `checkRequestOp`). -/
theorem v3rpc.checkTxnRequest_loeb
    (hRange : v3rpc.checkRangeRequest.spec (GF := GF) (hG := hG))
    (hPut : v3rpc.checkPutRequest.spec (GF := GF) (hG := hG))
    (hDel : v3rpc.checkDeleteRequest.spec (GF := GF) (hG := hG)) :
    v3rpc.checkTxnRequest.spec (GF := GF) (hG := hG) := by
  intro r cs ts es n
  iloeb as IH generalizing %r %cs %ts %es %n
  wp_start as #Hr
  ihave #IHT : v3rpc.txnChkT $$ []
  · iunfold v3rpc.txnChkT; iexact IH
  iclear IH
  ihave Hinit : (go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.v3rpcInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hinit with ⟨-, ⟨#HeK, -, -, -, #HeT, -, -⟩, -, -⟩
  iunfold go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.errVarSet at HeK HeT
  icases HeK with ⟨%eK, #HeK, #SeK⟩
  icases HeT with ⟨%eT, #HeT, #SeT⟩
  iunfold v3rpc.txnReqIs at Hr
  icases Hr with ⟨%Hrn, %csl, %ssl, %fsl, %cps, %sps, %fps, #Hc, #Hcs, #Hcm, #Hs, #Hss, #Hsm,
    #Hf, #Hfs, #Hfm⟩
  ihave %Hcl := ownSlice_len _ _ _ $$ Hcs
  ihave %Hsl := ownSlice_len _ _ _ $$ Hss
  ihave %Hfl := ownSlice_len _ _ _ $$ Hfs
  ihave %Hsml := v3rpc.reqOpsIs_length _ _ $$ Hsm
  ihave %Hfml := v3rpc.reqOpsIs_length _ _ $$ Hfm
  iunfold txn.comparesIs at Hcm
  icases Hcm with ⟨%Hcml, #Hcm⟩
  wp_auto
  wp_bind (If (Val #(decide (sint.Z csl.len < sint.Z ssl.len))) _ _)
  iapply (wp_wand_r (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ r_ptr ↦ r ∗ ∃ oc : w64, opc_ptr ↦ oc ∗
      ⌜sint.Z oc = max (sint.Z csl.len) (sint.Z ssl.len)⌝)))
  isplitl [opc r]
  · wp_if_destruct
    · (try wp_auto)
      iframe
      ipureintro; omega
    · iframe
      ipureintro
      omega
  iintro %v ⟨%Hv, r, %oc, opc, %Hoc⟩
  subst Hv
  wp_auto
  wp_bind (If (Val #(decide (sint.Z oc < sint.Z fsl.len))) _ _)
  iapply (wp_wand_r (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ r_ptr ↦ r ∗ ∃ oc' : w64, opc_ptr ↦ oc' ∗
      ⌜sint.Z oc' = max (sint.Z oc) (sint.Z fsl.len)⌝)))
  isplitl [opc r]
  · wp_if_destruct
    · (try wp_auto)
      iframe
      ipureintro; omega
    · iframe
      ipureintro
      omega
  iintro %v ⟨%Hv, r, %oc', opc, %Hoc'⟩
  subst Hv
  have Hw : sint.Z oc' = (v3rpc.txnWidth cs ts es : Int) := by
    unfold v3rpc.txnWidth
    rw [Hoc', Hoc]
    have h1 : (cs.length : Int) = sint.Z csl.len := by
      rw [← Hcml, Hcl.1]; simp only [sint.nat]; exact Int.toNat_of_nonneg Hcl.2
    have h2 : (ts.length : Int) = sint.Z ssl.len := by
      rw [← Hsml, Hsl.1]; simp only [sint.nat]; exact Int.toNat_of_nonneg Hsl.2
    have h3 : (es.length : Int) = sint.Z fsl.len := by
      rw [← Hfml, Hfl.1]; simp only [sint.nat]; exact Int.toNat_of_nonneg Hfl.2
    omega
  wp_auto
  wp_if_destruct
  · iapply HΦ
    rw [v3rpc.txnCheck_eq, ite_eq_left (by omega)]
    unfold v3rpc.checkRes txn.errVarIs v3rpc.CheckErr.var
    iexists eT; iframe HeT; itrivial
  have Hwn : ¬ sint.Z n < (v3rpc.txnWidth cs ts es : Int) := by omega
  have Hcsl : (cs.length : Int) = sint.Z csl.len := by
    rw [← Hcml, Hcl.1]; simp only [sint.nat]; exact Int.toNat_of_nonneg Hcl.2
  ihave HI : iprop(∃ (j : w64) (q : Loc),
      "i" ∷ i_ptr ↦ j ∗ "c" ∷ c_ptr ↦ q ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z csl.len ∧
        ∀ (k : Nat) (cm : CmpModel), k < (sint.Z j).toNat → cs[k]? = some cm → cm.key ≠ []⌝)
      $$ [i c]
  · iexists W64 0, _
    iframe i c
    ipureintro
    refine ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; exact Hcl.2,
      fun k cm hk _ => by simp at hk⟩
  wp_for HI
  wp_if_destruct
  · have Hif' : sint.Z j < sint.Z csl.len := by simpa using Hif
    obtain ⟨pc, hp⟩ : ∃ p, cps[(sint.Z j).toNat]? = some p :=
      ⟨_, List.getElem?_eq_getElem (by rw [Hcml]; omega)⟩
    obtain ⟨cm, hcm⟩ : ∃ cm, cs[(sint.Z j).toNat]? = some cm :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z csl.len := ⟨Hj.1, Hif'⟩
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index csl (sint.Z j) cps DFrac.discard pc Hj.1 $$ [] as -
    · iframe Hcs; ipureintro; exact hp
    ihave #Hp := Hcm $$ %_ %pc %cm [] []
    · ipureintro; exact hp
    · ipureintro; exact hcm
    iunfold txn.compareIs at Hp
    icases Hp with ⟨%Hpn, %ksl, %esl, %e, %u, -, -, #HK, #Hk, -⟩
    ihave %Hkl := ownSlice_len _ _ _ $$ Hk
    wp_auto
    wp_if_destruct
    · wp_for_post
      iapply HΦ
      have hany : (cs.any fun c => decide (c.key = [])) = true := by
        rw [List.any_eq_true]
        refine ⟨cm, List.mem_of_getElem? hcm, ?_⟩
        have : cm.key = [] := List.eq_nil_of_length_eq_zero (by rw [Hkl.1]; word)
        simp [this]
      rw [v3rpc.txnCheck_eq, ite_eq_right_iff.mpr (fun h => absurd h Hwn), ite_eq_left hany]
      unfold v3rpc.checkRes txn.errVarIs v3rpc.CheckErr.var
      iexists eK; iframe HeK; itrivial
    · wp_for_post
      iframe
      iexists j + W64 1, pc
      iframe
      ipureintro
      refine ⟨by word, by word, fun k cm' hk hk' => ?_⟩
      by_cases hkj : k < (sint.Z j).toNat
      · exact Hj.2.2 k cm' hkj hk'
      · have : k = (sint.Z j).toNat := by
          have : (sint.Z (j + W64 1)).toNat = (sint.Z j).toNat + 1 := by word
          omega
        subst this
        rw [hcm] at hk'
        cases hk'
        intro h
        apply Hif
        rw [h] at Hkl
        simp only [List.length_nil] at Hkl
        have h0 : sint.Z ksl.len = 0 := by
          have h3 : (sint.Z ksl.len).toNat = 0 := Hkl.1.symm
          have := Hkl.2; omega
        word
  have hnone : (cs.any fun c => decide (c.key = [])) = false := by
    rw [Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    obtain ⟨cm, hmem, hk⟩ := hany
    obtain ⟨k, hk', hkcm⟩ := List.getElem_of_mem hmem
    have hj : sint.Z j = sint.Z csl.len := by omega
    exact Hj.2.2 k cm (by omega) (by rw [← hkcm]; exact List.getElem?_eq_getElem hk')
      (by simpa using hk)
  obtain ⟨m, Hmdef⟩ : ∃ m : Int, m = sint.Z n - (v3rpc.txnWidth cs ts es : Int) := ⟨_, rfl⟩
  have Hm' : sint.Z (n - oc') = m := by
    rw [Hmdef]
    have : 0 ≤ sint.Z oc' := by have := Hfl.2; omega
    word
  ihave HI : iprop(∃ (j : w64) (q : Loc),
      "i" ∷ i_ptr ↦ j ∗ "u" ∷ u_ptr ↦ q ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z ssl.len ∧
        v3rpc.opsCheck m (ts.take (sint.Z j).toNat) = none⌝) $$ [i u]
  · iexists W64 0, _
    iframe i u
    ipureintro
    refine ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; exact Hsl.2, ?_⟩
    simp [v3rpc.opsCheck_nil]
  wp_for HI
  wp_if_destruct
  · have Hif' : sint.Z j < sint.Z ssl.len := by simpa using Hif
    have Hpl : (sps.length : Int) = sint.Z ssl.len := by
      rw [Hsl.1]; simp only [sint.nat]; exact Int.toNat_of_nonneg Hsl.2
    obtain ⟨pu, hp⟩ : ∃ p, sps[(sint.Z j).toNat]? = some p :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z ssl.len := ⟨Hj.1, Hif'⟩
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index ssl (sint.Z j) sps DFrac.discard pu Hj.1 $$ [] as -
    · iframe #; ipureintro; exact hp
    ihave ⟨%uo, %huo, #Hu⟩ := v3rpc.reqOpsIs_elem _ _ _ pu hp $$ Hsm
    (try wp_auto)
    wp_apply (v3rpc.checkRequestOp_of hRange hPut hDel pu uo (n - oc')) $$ [$Hpkg $Hu $IHT]
      as %err Herr
    rw [Hm'] at *
    have Htake := v3rpc.opsCheck_take_succ m ts (sint.Z j).toNat uo huo
    cases hu : v3rpc.opCheck m uo with
    | none =>
      simp only [v3rpc.checkRes]
      icases Herr with %Hee
      subst Hee
      wp_auto
      wp_for_post
      iframe
      iexists j + W64 1, pu
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show (sint.Z (j + W64 1)).toNat = (sint.Z j).toNat + 1 by word, Htake, Hj.2.2, hu]
    | some ce =>
      simp only [v3rpc.checkRes]
      icases Herr with #Herr
      ihave He := Herr
      iunfold txn.errVarIs at He
      icases He with ⟨%ee, -, %Hee⟩
      subst Hee
      wp_auto
      wp_for_post
      iapply HΦ
      have hall : v3rpc.opsCheck m ts = some ce := by
        rw [← List.take_append_drop ((sint.Z j).toNat + 1) ts, v3rpc.opsCheck_append, Htake,
          Hj.2.2, hu]
      rw [v3rpc.txnCheck_eq, ite_eq_right_iff.mpr (fun h => absurd h Hwn), hnone]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Hmdef]
      rw [hall]
      iexact Herr
  have Hdone_ts : v3rpc.opsCheck m ts = none := by
    have hj : sint.Z j = sint.Z ssl.len := by omega
    have hl : (ts.length : Int) = sint.Z ssl.len := by
      rw [← Hsml, Hsl.1]; simp only [sint.nat]; exact Int.toNat_of_nonneg Hsl.2
    have := Hj.2.2
    rwa [show (sint.Z j).toNat = ts.length by omega, List.take_length] at this
  (try wp_auto)
  ihave HI : iprop(∃ (j : w64) (q : Loc),
      "i" ∷ i_ptr ↦ j ∗ "u" ∷ u_ptr ↦ q ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z fsl.len ∧
        v3rpc.opsCheck m (es.take (sint.Z j).toNat) = none⌝) $$ [i u]
  · iexists W64 0, _
    iframe i u
    ipureintro
    refine ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; exact Hfl.2, ?_⟩
    simp [v3rpc.opsCheck_nil]
  wp_for HI
  by_cases hlt : sint.Z j < sint.Z fsl.len
  · simp only [hlt, _root_.decide_true, ↓reduceIte]
    (try wp_auto)
    have Hif' : sint.Z j < sint.Z fsl.len := hlt
    have Hpl : (fps.length : Int) = sint.Z fsl.len := by
      rw [Hfl.1]; simp only [sint.nat]; exact Int.toNat_of_nonneg Hfl.2
    obtain ⟨pu, hp⟩ : ∃ p, fps[(sint.Z j).toNat]? = some p :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have Hbnd : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z fsl.len := ⟨Hj.1, Hif'⟩
    simp only [Hbnd, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index fsl (sint.Z j) fps DFrac.discard pu Hj.1 $$ [] as -
    · iframe #; ipureintro; exact hp
    ihave ⟨%uo, %huo, #Hu⟩ := v3rpc.reqOpsIs_elem _ _ _ pu hp $$ Hfm
    (try wp_auto)
    wp_apply (v3rpc.checkRequestOp_of hRange hPut hDel pu uo (n - oc')) $$ [$Hpkg $Hu $IHT]
      as %err Herr
    rw [Hm'] at *
    have Htake := v3rpc.opsCheck_take_succ m es (sint.Z j).toNat uo huo
    cases hu : v3rpc.opCheck m uo with
    | none =>
      simp only [v3rpc.checkRes]
      icases Herr with %Hee
      subst Hee
      wp_auto
      wp_for_post
      iframe
      iexists j + W64 1, pu
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show (sint.Z (j + W64 1)).toNat = (sint.Z j).toNat + 1 by word, Htake, Hj.2.2, hu]
    | some ce =>
      simp only [v3rpc.checkRes]
      icases Herr with #Herr
      ihave He := Herr
      iunfold txn.errVarIs at He
      icases He with ⟨%ee, -, %Hee⟩
      subst Hee
      wp_auto
      wp_for_post
      iapply HΦ
      have hall : v3rpc.opsCheck m es = some ce := by
        rw [← List.take_append_drop ((sint.Z j).toNat + 1) es, v3rpc.opsCheck_append, Htake,
          Hj.2.2, hu]
      rw [v3rpc.txnCheck_eq, ite_eq_right_iff.mpr (fun h => absurd h Hwn), hnone]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Hmdef]
      rw [Hdone_ts, hall]
      iexact Herr
  have Hif : ¬ sint.Z j < sint.Z fsl.len := hlt
  simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
  have Hdone_es : v3rpc.opsCheck m es = none := by
    have hj : sint.Z j = sint.Z fsl.len := by omega
    have hl : (es.length : Int) = sint.Z fsl.len := by
      rw [← Hfml, Hfl.1]; simp only [sint.nat]; exact Int.toNat_of_nonneg Hfl.2
    have := Hj.2.2
    rwa [show (sint.Z j).toNat = es.length by omega, List.take_length] at this
  wp_auto
  iapply HΦ
  rw [v3rpc.txnCheck_eq, ite_eq_right_iff.mpr (fun h => absurd h Hwn), hnone]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← Hmdef, Hdone_ts, Hdone_es]
  unfold v3rpc.checkRes
  itrivial

end proof

end EtcdGrove
end Perennial
