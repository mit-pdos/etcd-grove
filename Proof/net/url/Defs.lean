/-
The vocabulary of net/url's specs (`Spec/net/url/`): the pure functions of `Proof/net/url/Escape.lean`,
net/url's package fact `urlInit` (`Proof/net/url/PkgInit.lean`: `table` holds `encTableList`), and
`unescRes s mode`, what `unescape(s, mode)` returns as Go values (the decoded string and `nil`, or
`""` and its error, an `EscapeError` or an `InvalidHostError` of the offending bytes).
-/
module

public import Proof.net.url.PkgInit

@[expose] public section

noncomputable section

namespace Perennial

namespace net.url

section defs
variable [GooseExts] [GoGlobalContext]

/-- The error value of an `UnescErr`: `EscapeError(e)` or `InvalidHostError(e)` as an `error`. -/
def unescErrV : UnescErr → GoInterface
  | .escape e => interface.mkOk EscapeError.ty #e
  | .host e => interface.mkOk InvalidHostError.ty #e

/-- `unescape(s, mode)`'s results. -/
def unescRes (s : List w8) (mode : w8) : GoString × GoInterface :=
  match unescapeF s mode with
  | .ok t => (t, interface.nil)
  | .error e => ([], unescErrV e)

end defs

section lemmas
open Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The table's entry for `c`, from net/url's fact. -/
theorem urlInit_table_get (c : w8) :
    isPkgInit (PROP := IProp GF) pkg_id.net.url ⊢
      ∃ t : GoArray w8 256, globalAddr table ↦□ t ∗ ⌜t.arr[c.toNat]? = some (encTable c)⌝ := by
  iintro #Hpkg
  ihave #Hu : (urlInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  iunfold urlInit at Hu
  icases Hu with ⟨⟨%t, #Ht, %Htv⟩, -⟩
  iexists t
  iframe Ht
  ipureintro
  rw [Htv]; exact encTableList_get c

end lemmas


/-! ### `URL.String` (etcd-grove#94 pinH H1v, 2026-12-16) -/

section urlString
variable [GooseExts]

/-- **`u.String()`** (go1.27.3 `net/url/url.go:798-872`) of a URL with a scheme, no opaque part, no
user, `OmitHost` false and no fragment (`URL.String.spec`'s premises): the scheme and `:`
(`url.go:819-822`); `//` when the host or the path is non-empty (`url.go:830-832`); the host escaped
in mode `encodeHost` (`url.go:837-839`, nothing for an empty host: `escapeF [] _ = []`); `/` when the
escaped path (`EscapedPath`, `url.go:842`) is non-empty, does not start with `/` and the host is
non-empty (`url.go:850-852`); the escaped path (`url.go:863`); `?` and the raw query when `ForceQuery`
or the raw query is non-empty (`url.go:865-868`). (The `%2F` branch, `url.go:843-849`, needs
`OmitHost`; the `./` one, `url.go:853-862`, an empty buffer, which the scheme rules out.) -/
def urlStringF (u : URL) : GoString :=
  u.Scheme' ++ go!":" ++
    (if u.Host' ≠ [] ∨ u.Path' ≠ [] then go!"//" else []) ++
    escapeF u.Host' mHost ++
    (if escapedPathF u.RawPath' u.Path' ≠ [] ∧ (escapedPathF u.RawPath' u.Path').head? ≠ some (W8 47) ∧
        u.Host' ≠ [] then go!"/" else []) ++
    escapedPathF u.RawPath' u.Path' ++
    (if u.ForceQuery' = true ∨ u.RawQuery' ≠ [] then go!"?" ++ u.RawQuery' else [])

end urlString

/-- **The string of `url.URL{Scheme: "http", Host: host, Path: path}`** (`urlStringF` of that URL,
`urlStringF_http`): `http:`, `//` unless both are empty, the host escaped (`encodeHost`), a `/` between
a non-empty host and a non-empty escaped path not starting with `/`, the escaped path (`RawPath`
empty: `"*"` for `"*"`, else `escape(path, encodePath)`). -/
def urlStrOf (host path : GoString) : GoString :=
  go!"http" ++ go!":" ++
    (if host ≠ [] ∨ path ≠ [] then go!"//" else []) ++
    escapeF host mHost ++
    (if escapedPathF [] path ≠ [] ∧ (escapedPathF [] path).head? ≠ some (W8 47) ∧ host ≠ []
      then go!"/" else []) ++
    escapedPathF [] path

/-- `urlStringF` of a URL of only the scheme `http`, a host and a path is `urlStrOf`. -/
theorem urlStringF_http [GooseExts] (u : URL) (hs : u.Scheme' = go!"http") (hr : u.RawPath' = [])
    (hq : u.RawQuery' = []) (hf : u.ForceQuery' = false) :
    urlStringF u = urlStrOf u.Host' u.Path' := by
  unfold urlStringF urlStrOf
  rw [hs, hr, hq, hf]
  simp


end net.url

end Perennial
