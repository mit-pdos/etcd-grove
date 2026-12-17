/-
httpguts' token table (Go 1.27.3's vendored `golang.org/x/net/http/httpguts`, `httplex.go`), as its
package fact (`Base.lean`) and net/http's `httpEnv` (`Net/Proof/net/http/Defs.lean`) name it:

* `net.http.fieldByte c`: `c` may be in a header field name (textproto's `validHeaderFieldByte`,
  RFC 7230's `tchar`).
* `tokenTable` (persistent): the package variable `isTokenTable` holds, for each byte `c`,
  `fieldByte c`, as its initializer (an array literal, translated) sets it; nothing writes it after.

(#61, 2026-12-16: out of `Net/Proof/net/http/Defs.lean`, unchanged, so that httpguts' package fact
can be `tokenTable`; until then that fact was `True` and `tokenTable` a part of net/http's interim
axiom.)
-/
module

public import Net.GeneratedProof.vendor.golang_org.x.net.http.httpguts
public import Perennial.Proof.ProofPrelude

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace net.http

/-- See the file header (RFC 7230's `tchar`). -/
def fieldByte (c : w8) : Bool :=
  decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨
  (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨
  c ∈ [W8 33, W8 35, W8 36, W8 37, W8 38, W8 39, W8 42, W8 43, W8 45, W8 46, W8 94, W8 95,
    W8 96, W8 124, W8 126])

end net.http

namespace vendor.golang_org.x.net.http.httpguts

section env
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- httpguts' `isTokenTable` holds, for each byte `c`, whether it is RFC 7230's `tchar`
(`net.http.fieldByte c`), as its initializer (an array literal, translated) sets it; nothing writes
it after (persistent). httpguts' package fact (`Base.lean`). -/
def tokenTable : IProp GF :=
  iprop(∃ t : GoArray Bool 256, globalAddr vendor.golang_org.x.net.http.httpguts.isTokenTable ↦□ t ∗
    ⌜∀ c : w8, t.arr[c.toNat]? = some (net.http.fieldByte c)⌝)

instance tokenTable_persistent : Persistent (tokenTable (GF := GF)) := by
  unfold tokenTable; infer_instance

end env

end vendor.golang_org.x.net.http.httpguts
end Perennial
