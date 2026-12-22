/-
`bcrypt.CompareHashAndPassword` (`golang.org/x/crypto/bcrypt`, v0.57.0, the version etcd's
`server/go.mod` requires): the trust boundary of password hashing (the auth plan's D-AU6, E2j,
2026-10-26). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Base
public import Spec.golang_org.x.crypto.bcrypt.Model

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

/-- **`bcrypt.CompareHashAndPassword(hashedPassword, password)`**: returns some error (`nil` when
the password matches the hash), reading both slices and keeping them. **The answer**
(`bcrypt.verdictBy`, 2026-12-21, #101): on a stored hash of bcrypt's form, `nil` iff the password's hash at
the stored cost and salt is the stored one; on any other bytes nothing is promised. It does not say that
another password is refused: that takes `bcrypt.NoCollision` of the two (until then nothing was promised of
any answer, D-AU6). The package fact (`bcryptInit`) keeps the
error variable the function returns from being reassigned to `nil`. Faithful to the Go code: it
parses the hash (`newFromHash`, an error for a hash shorter than `minHashSize` or with a bad
version or cost; the slicing after that is within the checked length), runs `bcrypt` (an error
from `expensiveBlowfishSetup` for a bad salt) and compares in constant time, with no panic and
no write to its arguments. -/
abbrev bcrypt.CompareHashAndPassword.spec : Prop :=
  ∀ (hash pw : GoSlice) (h p : List w8) (dh dp : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.golang_org.x.crypto.bcrypt ∗ hash ↦*{dh} h ∗
      pw ↦*{dp} p }}
    (App (App (Val (@! golang_org.x.crypto.bcrypt.CompareHashAndPassword)) (Val #hash)) (Val #pw))
  {{ (err : GoInterface), RET #err; hash ↦*{dh} h ∗ pw ↦*{dp} p ∗
      ⌜bcrypt.verdictBy bcrypt.rawHash h p (err = GoInterface.nil)⌝ }}

end spec

end EtcdGrove
end Perennial
