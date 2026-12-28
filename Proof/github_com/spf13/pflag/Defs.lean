/-
The vocabulary of pflag's specs (`Spec/github_com/spf13/pflag/`), for what etcd's `etcdmain` runs when its package is initialized: declaring
the flags of `etcd gateway start` and `etcd grpc-proxy start`. `pflag.ownFlagSet f names`: a flag set without a normalization function,
and the names of its flags; the flags themselves are not described, since nothing that is translated parses or prints them.
Lean-first (real start-up, 2026-12-25; no Rocq counterpart).
-/
module

public import Proof.k8s_io.apiserver.pkg.storage.etcd3.Base
public import Proof.flag.Lemmas
public import Proof.flag.Values
public import Proof.encoding.csv.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The flag set `f`, with flags named `names` (see the file header). -/
def pflag.ownFlagSet (f : Loc) (names : List GoString) : IProp GF :=
  iprop(∃ (v : _root_.Perennial.github_com.spf13.pflag.FlagSet) (fm : GMap GoString Loc) (fls : List Loc),
    f ↦ v ∗ flag.ownMapN v.formal' fm ∗ v.orderedFormal' ↦* fls ∗ ownSliceCap Loc v.orderedFormal' (DFrac.own 1) ∗
    ⌜v.normalizeNameFunc' = func.nil ∧ ∀ n, (fm !! n).isSome ↔ n ∈ names⌝)

/-- `v.String()` returns some text while its owner holds `P` (persistent). -/
abbrev pflag.valueOk (v : GoInterface) (P : IProp GF) : IProp GF := flag.valueText v (fun _ => True) P

/-- The value at `p`, of a type whose `String` runs with `P`. -/
theorem pflag.valueOk_ptr (T : go.GoType) (p : Loc) (P : IProp GF) :
    (□ ∀ Φ : val → IProp GF, P -∗ ▷ (∀ s : GoString, P -∗ Φ #s) -∗
      WP (App (Val #(methods (go.GoType.PointerType T) go!"String" #p)) (Val #())) {{ Φ }}) ⊢ pflag.valueOk (flag.ptrValue T p) P := by
  iintro #H
  unfold pflag.valueOk flag.valueText
  iexists ⟨go.GoType.PointerType T, #p⟩
  isplitr
  · ipureintro; rfl
  iintro !> %Φ HP HΦ
  iapply H $$ HP
  inext
  iintro %s HP
  iapply HΦ
  iframe

end defs

end EtcdGrove
end Perennial
