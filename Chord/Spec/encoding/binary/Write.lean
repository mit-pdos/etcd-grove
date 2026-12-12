/- Lean-first (no Rocq counterpart).

`encoding/binary.Write`'s spec, for the one case `localVnode.genId` uses: a `uint16` in
big-endian order to a SHA-1 digest (`w` the `*digest` as an `io.Writer`). The digest absorbs
`be16 v`; the error is nil (`digest.Write` never fails).
-/
module

public import Chord.Spec.encoding.binary.bigEndian__PutUint16
public import Perennial.Proof.crypto.sha1.Base
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.binary.Assumptions]
variable [sha1_sem : crypto.sha1.Assumptions]

/-- See the file header. -/
abbrev encoding.binary.Write.spec : Prop :=
  ∀ (d : Loc) (dv : crypto.sha1.digest) (m : List w8) (be : encoding.binary.bigEndian) (v : w16),
  crypto.fips140.GodebugFips140Off →
  crypto.sha1.absorbed dv m →
  {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha1 ∗ d ↦ dv }}
    (App (App (App (Val (@! encoding.binary.Write))
      (Val #(interface.mkOk (go.GoType.PointerType crypto.sha1.digest.ty) #d)))
      (Val #(interface.mkOk encoding.binary.bigEndian.ty #be))) (Val #(interface.mkOk go.uint16 #v)))
  {{ RET #interface.nil; ∃ dv' : crypto.sha1.digest, d ↦ dv' ∗
      ⌜crypto.sha1.absorbed dv' (m ++ encoding.binary.be16 v)⌝ }}

end spec

end Perennial
