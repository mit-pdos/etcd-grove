/-
`io.MultiWriter(writers...)` (`io/multi.go`): a fresh `*multiWriter` over the given writers. Of an argument that is itself a `*multiWriter` it reads
the writers, so the caller must know such a one is readable (`io.writerArgOk`: any writer of another type is, and so is what `MultiWriter`
returned). The spec says nothing of the writers the result holds, which no verified code writes to.

Proved over Perennial's translation of `io`, which now has the body (`io.MultiWriter.spec_holds`, `Proof/io/MultiWriterLinked.lean`, from
`io.wp_MultiWriter`; p2-mainlibs, 2026-12-28); `grpclog.NewLoggerV2`'s proof takes it as a hypothesis. (p2-su-cfg, 2026-12-24) Lean-first.
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.GeneratedProof.io
public import Perennial.Proof.io.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A writer `io.MultiWriter` may be given** (persistent): of any dynamic type but `*multiWriter`, or a `*multiWriter` whose list of writers is
read-only for good. -/
def io.writerArgOk (w : GoInterface) : IProp GF :=
  iprop(⌜∀ v : val, w ≠ interface.mkOk (go.GoType.PointerType _root_.Perennial.io.multiWriter.ty) v⌝ ∨
    ∃ (l : Loc) (sl : GoSlice) (ws : List GoInterface), ⌜w = interface.mkOk (go.GoType.PointerType _root_.Perennial.io.multiWriter.ty) #l⌝ ∗
      l.[_root_.Perennial.io.multiWriter, go!"writers"] ↦□ sl ∗ sl ↦*{DFrac.discard} ws)

instance io.writerArgOk_persistent (w : GoInterface) : Persistent (io.writerArgOk (GF := GF) w) := by
  unfold io.writerArgOk; infer_instance

/-- A writer of another dynamic type is one. -/
theorem io.writerArgOk_of_ty (t : go.GoType) (v : val) (h : t ≠ go.GoType.PointerType _root_.Perennial.io.multiWriter.ty) :
    ⊢ io.writerArgOk (GF := GF) (interface.mkOk t v) := by
  unfold io.writerArgOk
  ileft
  ipureintro
  intro v' h'
  unfold interface.mkOk at h'
  injection h' with h'
  injection h' with h'
  exact h h'

/-- See the file header. -/
abbrev io.MultiWriter.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (ws : List GoInterface),
  {{ sl ↦*{dq} ws ∗ [∗list] w ∈ ws, io.writerArgOk (GF := GF) w }}
    (App (Val (@! _root_.Perennial.io.MultiWriter)) (Val #sl))
  {{ (w : GoInterface), RET #w; sl ↦*{dq} ws ∗ io.writerArgOk w }}

end spec

end EtcdGrove
end Perennial
