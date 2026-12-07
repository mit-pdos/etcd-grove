/-
Lean-first (no Rocq counterpart).

**What the lease-timing workload reads of a transaction's responses** (`rangeVal`, `ownLost`;
`examples/etcd/dist/leasetiming`), over the client's model of a `*pb.TxnResponse`'s `Responses` (`OpRespM`,
`txnRespMsg`): the value of a range response's first key-value, and whether the ownership key's range response
finds it absent or under another lease. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

section defs
variable [GooseExts]

/-- **The response at `i`, if any, is a range response** (what `GetResponseRange`'s spec covers; the workload's
`rangeVal`/`ownLost` read only the responses of gets). -/
def rangeAt (rs : List OpRespM) (i : Nat) : Prop :=
  ∀ m, rs[i]? = some m → ∃ rev kvs more count, m = OpRespM.range rev kvs more count

/-- The value of the first key-value, `""` (`[]`) if none. -/
def firstVal : List EtcdKv → GoString
  | [] => []
  | kv :: _ => kv.value

/-- **`rangeVal`'s result**: the value of the first key-value of the range response at `i`, `""` if there is no
response at `i` or it has no key-value. -/
def rangeValOf (rs : List OpRespM) (i : Nat) : GoString :=
  match rs[i]? with
  | some (OpRespM.range _ kvs _ _) => firstVal kvs
  | _ => []

/-- **`ownLost`'s result**: the range response at `0` finds no key-value, or its first under a lease other than
`l`; `false` without a response. -/
def ownLostOf (rs : List OpRespM) (l : w64) : Bool :=
  match rs[0]? with
  | some (OpRespM.range _ [] _ _) => true
  | some (OpRespM.range _ (kv :: _) _ _) => decide (kv.lease ≠ l)
  | _ => false

end defs

section lemmas
open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `opRespsMsg` element by element (the same as txnwork's `opRespsMsg_getElem` and authwork's
`opRespsMsg_getElem'`, whose modules this one should not import; the three belong in `InvKVConn`). -/
theorem opRespsMsg_at (ps : List Loc) (ms : List OpRespM) :
    opRespsMsg (GF := GF) ps ms ⊢
      ⌜ps.length = ms.length⌝ ∗ □ ∀ (k : Nat) (p : Loc) (m : OpRespM), ⌜ps[k]? = some p⌝ -∗
        ⌜ms[k]? = some m⌝ -∗ opRespMsg p m := by
  induction ps generalizing ms with
  | nil =>
    cases ms with
    | nil =>
      iintro -
      isplitr
      · ipureintro; rfl
      imodintro
      iintro %k %p %m %Hp
      simp at Hp
    | cons m ms =>
      unfold opRespsMsg
      iintro %H
      exact H.elim
  | cons p ps ih =>
    cases ms with
    | nil =>
      unfold opRespsMsg
      iintro %H
      exact H.elim
    | cons m ms =>
      show opRespMsg p m ∗ opRespsMsg ps ms ⊢ _
      iintro ⟨#Hp, Hr⟩
      ihave ⟨%Hl, #Hall⟩ := ih ms $$ Hr
      isplitr
      · ipureintro; simp [Hl]
      imodintro
      iintro %k %p' %m' %Hp' %Hm'
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at Hp' Hm'
        subst Hp' Hm'
        iexact Hp
      | succ k =>
        simp only [List.getElem?_cons_succ] at Hp' Hm'
        iapply Hall $$ %k %p' %m' %Hp' %Hm'

end lemmas

end leasetiming
end EtcdGrove
end Perennial
