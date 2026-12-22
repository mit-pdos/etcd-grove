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
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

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

/-- The manager as a `Manager`. -/
abbrev emIface (m : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType endpoints.endpointManager.ty) #m

end defs

end naming
end EtcdGrove
end Perennial
