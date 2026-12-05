/-
`jdec_S_string(b, i, p, e)` (jsongen's decoder of a `[]string`, membership's `json_model_gen.go`), two
triples (json-member2, 2026-12-04):
- `.1`, at a URL list's value of the decoded subset (`membership.strsOf v = some xs`: an array of plain
  strings, or `null`) into a nil slice: `*p` a slice holding `xs` (nil for `null`), the index after the
  value; `*e` untouched (and not owned);
- `.2`, any bytes where it is not stuck (`membership.decStrs bs i isNil = some (r, er', k)`, `*p` nil if
  `isNil`): `*p` as `r` says (kept, nil, or a fresh slice of the decoded strings), nil if the result says
  so, and (recover-proof item 2, 2026-12-04) non-nil otherwise when it was non-nil or `r` is an array (a fresh
  slice: `make`, then `append`), `k` the index after the value, an error recorded in `*e` if `er'`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMemberT
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.membership

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- See the file header. -/
abbrev membership.jdec_S_string.spec : Prop :=
  (∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (p e : Loc) (v : membership.JVal)
    (xs : List GoString) (rest : List w8),
  membership.strsOf v = some xs →
  bs.drop (uint.nat i) = v.json ++ rest →
  {{ (b ↦*{dq} bs ∗ p ↦ slice.nil : IProp GF) }}
    (App (App (App (App (Val (@! membership.jdec_S_string)) (Val #b)) (Val #i)) (Val #p)) (Val #e))
  {{ RET #(W64 ((uint.nat i + v.json.length : Nat) : Int));
      b ↦*{dq} bs ∗ ∃ s : GoSlice, p ↦ s ∗ s ↦* xs ∗ ⌜v.isNull = true ↔ s = slice.nil⌝ }}) ∧
  (∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (p e : Loc) (sp : GoSlice)
    (xs : List GoString) (isNil er : Bool) (r : membership.SRes) (er' : Bool) (k : Nat),
  membership.decStrs bs (uint.nat i) isNil = some (r, er', k) →
  (isNil = true → sp = slice.nil) →
  {{ (b ↦*{dq} bs ∗ p ↦ sp ∗ sp ↦* xs ∗ membership.errOwn e er : IProp GF) }}
    (App (App (App (App (Val (@! membership.jdec_S_string)) (Val #b)) (Val #i)) (Val #p)) (Val #e))
  {{ RET #(W64 (k : Int));
      b ↦*{dq} bs ∗ ∃ s : GoSlice, p ↦ s ∗ s ↦* (r.apply xs isNil).1 ∗
        ⌜(r.apply xs isNil).2 = true → s = slice.nil⌝ ∗
        ⌜(r.apply xs isNil).2 = false → (isNil = false → sp ≠ slice.nil) → s ≠ slice.nil⌝ ∗
        membership.errOwn e (er || er') }})

end spec

end EtcdGrove
end Perennial
