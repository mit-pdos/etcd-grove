/-
**The data directory as etcd's `main` finds it** (`server/etcdmain/etcd.go`, `identifyDataDirOrDie`; p2-su-main, 2026-12-24; Lean-first, no Rocq
counterpart).

* `DataDir`: what the caller holds of the directory `dir`, in one of two states. `.absent`: `dir` is a name of an existing directory and holds
  nothing (a member's first start). `.there`: `dir` is a directory, with a claim on the name `member` and a claim on the name `proxy`; the two may
  be fractions of one claim (a directory whose names are claimed whole), or two claims (at a restart the name `member` is claimed for good, and the
  others apart).
* `DataDir.type`: the type `identifyDataDirOrDie` gives it.
* `dirTypesInit`: the package's variables naming the types.
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdmain
public import Proof.os.NsS

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

namespace etcdmain

/-- A claim (a fraction) on names of a directory, and what it knows of them. -/
structure NameClaim where
  names : NameSet
  dq : DFrac
  h : NamesH

/-- What the caller holds of the data directory (see the file header). -/
inductive DataDir where
  /-- `child d b`, a name of the directory `d` (inode `j`) holding nothing. -/
  | absent (d b : GoString) (j : Ino) (dq : DFrac) (c : NameClaim)
  /-- A directory (inode `j`), with claims on its names `member` and `proxy`. -/
  | there (j : Ino) (dq : DFrac) (member proxy : NameClaim)

/-- The directory holds the name `member`. -/
def DataDir.hasMember : DataDir → Bool
  | .absent .. => false
  | .there _ _ m _ => (m.h.cur !! go!"member").isSome

/-- The directory holds the name `proxy`. -/
def DataDir.hasProxy : DataDir → Bool
  | .absent .. => false
  | .there _ _ _ p => (p.h.cur !! go!"proxy").isSome

/-- The directory's type: `member` for a member's (a restart), else `proxy`, else `empty` (a first start, or one that a crash interrupted before
it made `member`). -/
def DataDir.type (D : DataDir) : GoString :=
  if D.hasMember then go!"member" else if D.hasProxy then go!"proxy" else go!"empty"

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `etcdmain`'s package variables naming the types of a data directory (persistent; nothing writes them after the initializer). -/
def dirTypesInit : IProp GF :=
  iprop(globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.dirMember ↦□ go!"member" ∗
    globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.dirProxy ↦□ go!"proxy" ∗
    globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.dirEmpty ↦□ go!"empty")

instance dirTypesInit_persistent : Persistent (dirTypesInit (GF := GF)) := by
  unfold dirTypesInit; infer_instance

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The directory `dir` is in the state `D`**, with a fraction `qc` of the right to call the file system on it. -/
def DataDir.own (R : Roots) (dir : GoString) (qc : Qp) : DataDir → IProp GF
  | .absent d b j dq c => iprop(⌜dir = child d b ∧ NameOk b ∧ c.names.Mem b ∧ c.h.cur !! b = none⌝ ∗
      osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ osNames j c.names c.dq c.h)
  | .there j dq m p => iprop(⌜m.names.Mem go!"member" ∧ p.names.Mem go!"proxy"⌝ ∗
      osPathS R dir dq j ∗ osCallPerm (callKey R dir) qc ∗ osNames j m.names m.dq m.h ∗ osNames j p.names p.dq p.h)

end defs

end etcdmain

end EtcdGrove
end Perennial
