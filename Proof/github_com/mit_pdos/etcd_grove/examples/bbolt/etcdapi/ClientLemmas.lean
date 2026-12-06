/-
Lean-first (no Rocq counterpart).

# etcdapi: what the clients' proofs share (`oneShot`, `session`)

`OneShotReq t r`: the request `oneShot` sends for the transaction `t` (a one-shot transaction, or a view
or shared view of a read-only one that does not commit); what it asks to commit (`oneShotReq_commit`),
the shape of its answer and what a success means (`ansFor_oneShot`); the results' encoding read back.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Proto
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode Net
open bbolt (Data BktData BoltEnt bktEnts)

section pure
variable [GooseExts]

/-- The request `oneShot` sends for `t`. -/
def OneShotReq (t : TxnA) (r : Req) : Prop :=
  r = .txn t.writable t.commit t.ops ∨
    ((r = .view t.ops ∨ r = .shared t.ops) ∧ t.writable = false ∧ t.commit = false)

theorem oneShotReq_commit {t : TxnA} {r : Req} (h : OneShotReq t r) :
    commitTxn [r] = if t.writable && t.commit then some t else none := by
  obtain ⟨w, ops, c⟩ := t
  rcases h with rfl | ⟨rfl | rfl, hw, hc⟩
  · cases w <;> cases c <;> simp [commitTxn]
  · simp at hw hc; subst hw hc; simp [commitTxn]
  · simp at hw hc; subst hw hc; simp [commitTxn]

theorem oneShotReq_ok {t : TxnA} {r : Req} (h : OneShotReq t r) (hops : ∀ o ∈ t.ops, opOk t.writable o) :
    reqsOk [r] := by
  rcases h with rfl | ⟨rfl | rfl, hw, -⟩
  · exact hops
  · simp only [reqsOk]; intro o ho; have := hops o ho; rwa [hw] at this
  · simp only [reqsOk]; intro o ho; have := hops o ho; rwa [hw] at this

theorem encResult_length_pos (r : ResA) : 1 ≤ (encResult r).length := by
  simp [encResult, encByte]

theorem encResults_flat_length (res : List ResA) : res.length ≤ ((res.map encResult).flatten).length := by
  induction res with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
                   have := encResult_length_pos a; omega

theorem flat_drop_succ (res : List ResA) (i : Nat) (hi : i < res.length) :
    ((res.drop i).map encResult).flatten =
      encResult res[i] ++ ((res.drop (i + 1)).map encResult).flatten := by
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.flatten_cons]

/-- `oneShot`'s answer read up to its results: the code, the count, the results' bytes. -/
theorem results_init {bs rest1 rest2 : List w8} {code x0 : w8} {res : List ResA} {n : w64}
    {aok ok1 ok2 : Bool} (D0 : DecStep encByte bs aok x0 rest1 ok1)
    (D1 : DecStep encU64 rest1 ok1 n rest2 ok2) (hb : bs.length < 2 ^ 63)
    (h : bs = encByte code ++ encResults res) :
    x0 = code ∧ ok2 = aok ∧ n = W64 res.length ∧ res.length < 2 ^ 63 ∧
      rest2 = (res.map encResult).flatten := by
  obtain ⟨h1, h2, h3⟩ := D0.2.2 _ _ h
  have h' : rest1 = encU64 (W64 res.length) ++ (res.map encResult).flatten := by rw [h2]; rfl
  obtain ⟨h4, h5, h6⟩ := D1.2.2 _ _ h'
  have hl := encResults_flat_length res
  have : ((res.map encResult).flatten).length ≤ bs.length := by
    rw [h]; simp only [encResults, List.length_append]; omega
  exact ⟨h1, h6.trans h3, h4, by omega, h5⟩

/-! ### A session's requests -/

theorem sessOk_ops {w : Bool} {tail : List Req} :
    ∀ {ops : List EOp}, (∀ o ∈ ops, opOk w o) → sessOk w tail → sessOk w (ops.map .op ++ tail)
  | [], _, ht => ht
  | o :: ops, h, ht => by
    simp only [List.map_cons, List.cons_append, sessOk]
    exact ⟨h o (by simp), sessOk_ops (fun o' ho' => h o' (by simp [ho'])) ht⟩

theorem reqsOk_sess {w : Bool} {ops : List EOp} (h : ∀ o ∈ ops, opOk w o) :
    reqsOk (.begin w :: ops.map .op) := by
  have := sessOk_ops (tail := []) h (by simp [sessOk])
  rw [List.append_nil] at this
  exact this

theorem reqsOk_sess_fin {w c : Bool} {ops : List EOp} (h : ∀ o ∈ ops, opOk w o) :
    reqsOk (.begin w :: (ops.map .op ++ [.fin c])) :=
  sessOk_ops (tail := [.fin c]) h (by simp [sessOk])

theorem sessOps_ops (ops : List EOp) : sessOps (ops.map .op) = ops := by
  induction ops with
  | nil => rfl
  | cons o ops ih => simp only [sessOps, List.map_cons, List.filterMap_cons] at ih ⊢; rw [ih]

theorem sessOps_begin (w : Bool) (L : List Req) : sessOps (.begin w :: L) = sessOps L := by
  simp [sessOps]

theorem sessOps_fin (c : Bool) (L : List Req) : sessOps (L ++ [.fin c]) = sessOps L := by
  simp [sessOps, List.filterMap_append]

theorem commitTxn_ops (w : Bool) (ops : List EOp) : commitTxn (.begin w :: ops.map .op) = none := by
  cases w
  · rfl
  · simp only [commitTxn]
    rcases h : (ops.map Req.op).getLast? with _ | r
    · rfl
    · obtain ⟨o, -, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? h)
      rfl

theorem commitTxn_fin {w c : Bool} {ops : List EOp} {t : TxnA}
    (h : commitTxn (.begin w :: (ops.map .op ++ [.fin c])) = some t) :
    w = true ∧ c = true ∧ t = ⟨true, ops, true⟩ := by
  cases w <;> cases c <;> simp [commitTxn, sessOps_fin, sessOps_ops] at h ⊢
  exact h.symm

theorem runOpsA_last {B : Data} {w : Bool} {ops : List EOp} {o : EOp} {y : ResA}
    (h : (runOpsA B w (ops ++ [o])).2.getLast? = some y) :
    (runOpsA B w ops).2 ++ [y] = (runOpsA B w (ops ++ [o])).2 := by
  rw [runOpsA_snoc] at h ⊢
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at h
  rw [h]

end pure

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- **A one-shot request's answer**: a transaction's answer, its success with the token's event. -/
theorem ansFor_oneShot {t : TxnA} {r : Req} (h : OneShotReq t r) (k : ConvNames) (rs : List Req)
    (i : Nat) (a : Ans) :
    ansFor (GF := GF) k rs i r a ⊢ ∃ code res, ⌜a = .txn code res⌝ ∗
      (⌜txnGood code t.ops res⌝ → knownEv k.tok t res) := by
  obtain ⟨w, ops, c⟩ := t
  rcases h with rfl | ⟨rfl | rfl, hw, hc⟩ <;> cases a <;> simp only [ansFor] <;>
    (try simp only at hw hc) <;> (try subst hw hc)
  all_goals first
    | (iintro H; iexists _, _; isplitr; · ipureintro; rfl
       iexact H)
    | (iintro H; iexfalso; iexact H)

/-- **The answer to a conversation's only request** (`oneShot`'s): a transaction's answer, its success
with the token's event. -/
theorem oneShot_answer {t : TxnA} {r : Req} (h : OneShotReq t r) (c : GoInterface) (k : ConvNames)
    (x : Ans) :
    convC (GF := GF) c k [r] [x] ∗ ansOk k 0 x ⊢ ∃ code res, ⌜x = .txn code res⌝ ∗
      (⌜txnGood code t.ops res⌝ → knownEv k.tok t res) := by
  iintro ⟨Hc, Hok⟩
  unfold convC
  icases Hc with ⟨%cn, %a, %γs, %rb, -, -, Hreqs, -⟩
  unfold ansOk
  icases Hok with ⟨%rs', %r', Hlb, %Hr', #Hfor⟩
  icases mono_list_auth_lb_valid k.reqs 1 [r] rs' $$ Hreqs Hlb with %Hv
  have Hpre := Hv.2
  have : r' = r := by
    obtain ⟨u, hu⟩ := Hpre
    rcases rs' with _ | ⟨a, rs'⟩
    · simp at Hr'
    · simp at Hr'; subst Hr'
      simp at hu; exact hu.1
  subst this
  iapply ansFor_oneShot h k rs' 0 x $$ Hfor

/-- **The answer to a conversation's last request**: what it answers, the auth kept. -/
theorem convC_ans (c : GoInterface) (k : ConvNames) (rs : List Req) (ans : List Ans) (i : Nat)
    (x : Ans) (hl : rs.length = i + 1) :
    convC (GF := GF) c k rs ans ∗ ansOk k i x ⊢
      convC c k rs ans ∗ ∃ r, ⌜rs[i]? = some r⌝ ∗ □ ansFor k rs i r x := by
  iintro ⟨Hc, Hok⟩
  unfold convC
  icases Hc with ⟨%cn, %a, %γs, %rb, #Hconn, #Hslot, Hreqs, %Hrok, #Hasked, Hend, Hrdl, %Hlen,
    #Hanslb, #Hansok, %Hbnd⟩
  unfold ansOk
  icases Hok with ⟨%rs', %r', #Hlb, %Hr', #Hfor⟩
  ihave %Hv := mono_list_auth_lb_valid k.reqs 1 rs rs' $$ Hreqs Hlb
  have hi : i < rs'.length := (List.getElem?_eq_some_iff.1 Hr').1
  have : rs' = rs := Hv.2.eq_of_length (by have := Hv.2.length_le; omega)
  subst this
  isplitl [Hreqs Hend Hrdl]
  · iexists cn, a, γs, rb
    iframe Hreqs Hend Hrdl Hconn Hslot Hasked Hanslb Hansok
    all_goals first | done | (ipureintro; exact ⟨Hrok, Hlen, Hbnd⟩) | (ipureintro; exact Hbnd) | (ipureintro; exact ⟨Hrok, Hlen⟩) | (ipureintro; exact Hrok) | (ipureintro; exact Hlen) | skip
  iexists r'
  iframe Hfor
  ipureintro; exact Hr'

end laws

end bbolt_etcdapi
end EtcdGrove
end Perennial
