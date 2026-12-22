/-
The vocabulary of `client/v3/naming`'s specs (#102 item 7, 2026-12-22): the endpoints of a service kept in
etcd under `target + "/"`, each key's value the JSON of an `internal.Update` (`updateJson`). Lean-first (no
Rocq counterpart).

An update the manager is given is `UpM`: its operation (`Add` 0, `Delete` 1), key, address and clientv3
options (`upOp`: the `Op` it sends). Endpoints have a nil `Metadata` here.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.naming.endpoints.Base
public import Proof.go_etcd_io.etcd.client.v3.InvOp
public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Proof.go_etcd_io.etcd.client.v3.TxnRefusal
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.naming.endpoints.internal.Json

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace naming

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.client.v3.naming go_etcd_io.etcd.api.v3

section pure
variable [GooseExts]

/-- An update given to the manager (`*UpdateWithOpts`), its endpoint's `Metadata` nil. -/
structure UpM where
  op : w8
  key : GoString
  addr : GoString
  gs : List (OpFull → OpFull)

/-- `&UpdateWithOpts{Update: Update{Op, Key, Endpoint{Addr}}, Opts: osl}`. -/
def UpM.val (u : UpM) (osl : GoSlice) : endpoints.UpdateWithOpts :=
  { Update' := { Op' := u.op, Key' := u.key, Endpoint' := { Addr' := u.addr, Metadata' := GoInterface.nil } },
    Opts' := osl }

/-- The `Op` the manager sends for `u`: a put of the endpoint's JSON, or a delete. -/
def UpM.opM (u : UpM) : OpFull :=
  if u.op = W8 0 then opPutModel u.key (internal.updateJson (W8 0) u.addr) u.gs
  else opDeleteModel u.key u.gs

/-- **The manager of `target` takes `u`**: an `Add` or a `Delete` of a key under `target + "/"`, whose
options `OpPut` (`OpDelete`) accepts (it panics on the others). -/
def UpM.ok (target : GoString) (u : UpM) : Prop :=
  (target ++ go!"/") <+: u.key ∧
    ((u.op = W8 0 ∧ ¬ (opPutModel u.key (internal.updateJson (W8 0) u.addr) u.gs).putPanics) ∨
      (u.op = W8 1 ∧ ¬ opDeletePanics u.key u.gs))

/-- The transaction of the operations `ops`, unconditional. -/
def opsTxn (ops : List TxnOp) : TxnModel := { cmps := [], thenOps := ops, elseOps := [] }

/-- A transaction's operation is not itself a transaction's `Op`. -/
theorem txnOpOf_t {o : OpFull} {op : TxnOp} (h : txnOpOf o = some op) : o.t ≠ W64 4 := by
  intro h4
  unfold txnOpOf at h
  rw [h4] at h
  simp at h

/-- Each of a list of plain operations a transaction can run is one. -/
theorem txnOps_leaf : ∀ (os : List OpFull) (ops : List TxnOp),
    OpT.txnOps (os.map OpT.leaf) = some ops → ∀ o ∈ os, o.t ≠ W64 4
  | [], _, _, o, ho => nomatch ho
  | a :: os, ops, h, o, ho => by
    simp only [List.map_cons, OpT.txnOps, OpT.txnOp] at h
    split at h
    · rename_i x y hx hy
      rcases List.mem_cons.mp ho with rfl | ho
      · exact txnOpOf_t hx
      · exact txnOps_leaf os y hy o ho
    · cases h

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.naming.endpoints.Assumptions]

/-- **The update `u` at `l`** (read-only; persistent), its options the models `u.gs`. -/
def isUp (l : Loc) (u : UpM) : IProp GF :=
  iprop(∃ osl : GoSlice, l ↦□ u.val osl ∗ optsAt osl u.gs)

instance isUp_persistent (l : Loc) (u : UpM) : Persistent (isUp (GF := GF) l u) := by
  unfold isUp; infer_instance

/-- The options slice of two options (`f1, f2`). -/
theorem optsAt_two (sl : GoSlice) (f1 f2 : GoFunc) (g1 g2 : OpFull → OpFull) :
    sl ↦*□ [f1, f2] ∗ optSpec (GF := GF) f1 g1 ∗ optSpec f2 g2 ⊢ optsAt sl [g1, g2] := by
  iintro ⟨#Hsl, #H1, #H2⟩
  iunfold optsAt
  iexists [f1, f2]
  iframe Hsl
  isplitr
  · ipureintro; rfl
  iintro !> %i %f %g %Hf %Hg
  rcases i with _ | _ | i
  · cases Hf; cases Hg; iexact H1
  · cases Hf; cases Hg; iexact H2
  · simp at Hf

/-- `isUp`, from the value. -/
theorem isUp_intro (l : Loc) (u : UpM) (osl : GoSlice) (v : endpoints.UpdateWithOpts) (h : v = u.val osl) :
    l ↦□ v ∗ optsAt osl u.gs ⊢ isUp (GF := GF) l u := by
  subst h
  iintro ⟨H1, H2⟩
  iunfold isUp
  iexists osl
  iframe H1 H2

/-- **The endpoint manager `m`** (`*endpointManager`, its fields never written) of the service `target`
over the client `cl`. -/
def isEM (m cl : Loc) (target : GoString) : IProp GF :=
  iprop(structFieldRef endpoints.endpointManager go!"client" m ↦□ cl ∗
    structFieldRef endpoints.endpointManager go!"target" m ↦□ target)

instance isEM_persistent (m cl : Loc) (target : GoString) : Persistent (isEM (GF := GF) m cl target) := by
  unfold isEM; infer_instance

/-- **A client `cl` of etcd's KV `γ`**: its `KV` field the `*kv` `api`. -/
def namingCli (cl api : Loc) (γ : KVNames) (dup : Bool) : IProp GF :=
  iprop(clientF cl go!"KV" ↦□
      interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api ∗
    isKv api γ dup)

instance namingCli_persistent (cl api : Loc) (γ : KVNames) (dup : Bool) :
    Persistent (namingCli (GF := GF) cl api γ dup) := by
  unfold namingCli; infer_instance

/-- **The caller's update for the transaction `t`** of `γ`'s state, `Q σ` its result when it commits at `σ`:
`txn.Commit.spec`'s writing case. -/
def upsAU (γ : KVNames) (dup : Bool) (t : TxnModel) (Q : KVState → IProp GF) : IProp GF :=
  iprop(□?dup AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
    <{ etcdKV γ (kvOpStep (.txn t) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>)

/-- The updates at `sl` (a `[]*UpdateWithOpts`, read-only) are `us`. -/
def upsAt (sl : GoSlice) (us : List UpM) : IProp GF :=
  iprop(∃ ls : List Loc, sl ↦*□ ls ∗ [∗list] l;u ∈ ls;us, isUp l u)

instance upsAt_persistent (sl : GoSlice) (us : List UpM) : Persistent (upsAt (GF := GF) sl us) := by
  unfold upsAt; infer_instance

/-- **The transaction of the updates `us` is one etcd takes** (pure; `txn.Commit.spec`'s premises): `ops`
its operations. -/
def upsTxnOk (target : GoString) (us : List UpM) (ops : List TxnOp) : Prop :=
  (∀ u ∈ us, u.ok target) ∧ OpT.txnOps (us.map fun u => .leaf u.opM) = some ops ∧
    txnDepthOk (txnWireOf (opsTxn ops)) ∧ txnNestOk (txnWireOf (opsTxn ops)) ∧
    txn.txnReadonly (txnWireOf (opsTxn ops)) = false ∧ txn.txnPlainK (txnWireOf (opsTxn ops)) ∧
    txnSizeOk (txnWireOf (opsTxn ops))

/-- **What an update returned**: `nil`, the transaction having run at the state `σ` of `Q σ` (etcd did not
refuse it), or a client error. -/
def upsOut (t : TxnModel) (Q : KVState → IProp GF) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ σ : KVState, Q σ ∗ ⌜¬ txnRefusedAt t σ ∧ kvLogOk σ⌝) ∨
    (⌜err ≠ GoInterface.nil⌝ ∗ kvErr err))

/-- The manager as a `Manager`. -/
abbrev emIface (m : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType endpoints.endpointManager.ty) #m

end defs

end naming
end EtcdGrove
end Perennial
