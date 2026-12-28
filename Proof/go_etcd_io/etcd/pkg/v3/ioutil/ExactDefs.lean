/-
**`pkg/v3/ioutil`'s exact-size reader** (`readcloser.go`, `NewExactReadCloser`; 2026-12-28): an
`*exactReadCloser` `l` of the reader `ri` and the size `total`.

* `ioutil.isExact l ri total γ` (persistent): its fields `rc` and `totalBytes`, never written, and its
  atomic counter `br`, in an invariant: `Close` reads it, maybe while a `Read` runs.
* `ioutil.exactCount γ r` (exclusive): its one reader's half of the counter: `r` has been read.
* `ioutil.exactCloseErr err`: what `Close` returns, `nil` or `ErrShortRead`'s value.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.ioutil.PkgInit
public import Proof.io.ExactReader
public import Proof.io.Defs
public import Perennial.Proof.sync.atomic.Base
public import Perennial.Ghost.GhostVar

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The counter's invariant's namespace. -/
abbrev ioutil.exactN : Namespace := nroot.@"exactrc"

/-- See the file header. -/
def ioutil.isExact (l : Loc) (ri : GoInterfaceOk) (total : w64) (γ : GName) : IProp GF :=
  iprop(structFieldRef ioutil.exactReadCloser go!"rc" l ↦□ GoInterface.ok ri ∗
    structFieldRef ioutil.exactReadCloser go!"totalBytes" l ↦□ total ∗
    inv ioutil.exactN iprop(∃ v : w64,
      sync.atomic.ownInt64 (structFieldRef ioutil.exactReadCloser go!"br" l) (DFrac.own 1) v ∗
      ghostVar γ (1 : Qp).half v))

instance ioutil.isExact_persistent (l : Loc) (ri : GoInterfaceOk) (total : w64) (γ : GName) :
    Persistent (ioutil.isExact (GF := GF) l ri total γ) := by
  unfold ioutil.isExact; infer_instance

/-- See the file header. -/
def ioutil.exactCount (γ : GName) (r : List w8) : IProp GF :=
  ghostVar γ (1 : Qp).half (W64 (r.length : Int))

/-- See the file header. -/
def ioutil.exactCloseErr (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨ globalAddr ioutil.ErrShortRead ↦□ err)

instance ioutil.exactCloseErr_persistent (err : GoInterface) :
    Persistent (ioutil.exactCloseErr (GF := GF) err) := by
  unfold ioutil.exactCloseErr; infer_instance

end defs

end EtcdGrove
end Perennial
