/-
The vocabulary of `url.Parse`'s spec and of its callees' (`Spec/net/url/`; mit-pdos/etcd-grove#81 D5,
2026-12-02): pure functions that follow Go 1.27.3's `url.go` step by step, over the pure functions of
Perennial's `strings` specs (`strings.lastIndex`, `internal.bytealg.index`, `internal.stringslite.cut`,
`strings.count`) and of `Proof/net/url/Escape.lean` (`unescapeF`, `escapeF`).

A result is a `URes`: `ok`, `err` (Go returns an error; which one is not stated), or `excluded`, the
branches the specs exclude by a premise (`parseHost`'s IP-literal branch, which calls `netip.ParseAddr`,
and its strict-colons check, an `http`/`https` host of two colons or more, which reads the `GODEBUG`
setting `urlstrictcolons`: `internal/godebug` and `net/netip` are names only). `url.Parse.spec`'s
premise is `parseOk raw`: `parseURL raw` is not `excluded`.
-/
module

public import Proof.net.url.Defs
public import Perennial.Proof.strings.Base
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial

namespace net.url

section defs
variable [GooseExts]

/-- A result of the model: Go's result, an error, or a branch the specs exclude. -/
inductive URes (α : Type) where
  | ok (a : α)
  | err
  | excluded

/-- Whether a result is `excluded`. -/
def URes.isExcluded {α : Type} : URes α → Bool
  | .excluded => true
  | _ => false

/-- `URes`'s bind: `err` and `excluded` propagate. -/
def URes.bind {α β : Type} : URes α → (α → URes β) → URes β
  | .ok a, f => f a
  | .err, _ => .err
  | .excluded, _ => .excluded

/-- `stringContainsCTLByte(s)`: a byte below `' '` or `0x7f`. -/
def ctlByte (b : w8) : Bool := decide (b < W8 32 ∨ b = W8 127)

def containsCTL (s : GoString) : Bool := s.any ctlByte

/-- An ASCII letter. -/
def isLetter (c : w8) : Bool :=
  decide ((97 ≤ uint.Z c ∧ uint.Z c ≤ 122) ∨ (65 ≤ uint.Z c ∧ uint.Z c ≤ 90))

/-- A digit, `+`, `-` or `.`: allowed in a scheme but not first. -/
def isSchemeRest (c : w8) : Bool :=
  decide ((48 ≤ uint.Z c ∧ uint.Z c ≤ 57) ∨ c = W8 43 ∨ c = W8 45 ∨ c = W8 46)

/-- `getScheme`'s loop from index `i` on, `cs` the bytes of `raw` from `i`: `some (scheme, rest)`,
or `none` (the error `"missing protocol scheme"`). -/
def getSchemeAux (raw : GoString) : Nat → List w8 → Option (GoString × GoString)
  | _, [] => some ([], raw)
  | i, c :: cs =>
    if isLetter c then getSchemeAux raw (i + 1) cs
    else if isSchemeRest c then (if i = 0 then some ([], raw) else getSchemeAux raw (i + 1) cs)
    else if c = W8 58 then (if i = 0 then none else some (raw.take i, raw.drop (i + 1)))
    else some ([], raw)

/-- `getScheme(rawURL)`: `some (scheme, path)`, or `none` for its error. -/
def getSchemeF (raw : GoString) : Option (GoString × GoString) := getSchemeAux raw 0 raw

/-- ASCII lower-casing, what `strings.ToLower` does to a scheme (`lowerAscii_lowersTo`). -/
def lowerByte (c : w8) : w8 := if W8 65 ≤ c ∧ c ≤ W8 90 then c + W8 32 else c

def lowerAscii (s : GoString) : GoString := s.map lowerByte

/-- A rune `validOptionalPort` accepts after the colon: `'0'` to `'9'`. -/
def portRune (r : w32) : Bool := decide (¬ (sint.Z r < 48 ∨ sint.Z r > 57))

/-- `validOptionalPort(port)`: empty, or `:` followed by runes `'0'`..`'9'`. -/
def validOptionalPortF (port : GoString) : Bool :=
  match port with
  | [] => true
  | c :: rest => decide (c = W8 58 ∧ (go.runes rest).all (fun e => portRune e.2) = true)

/-- A rune `validUserinfo` accepts. -/
def userinfoRune (r : w32) : Bool :=
  decide ((65 ≤ sint.Z r ∧ sint.Z r ≤ 90) ∨ (97 ≤ sint.Z r ∧ sint.Z r ≤ 122) ∨
    (48 ≤ sint.Z r ∧ sint.Z r ≤ 57) ∨
    sint.Z r ∈ ([45, 46, 95, 58, 126, 33, 36, 38, 39, 40, 41, 42, 43, 44, 59, 61, 37, 64] :
      List Int))

/-- `validUserinfo(s)`. -/
def validUserinfoF (s : GoString) : Bool := (go.runes s).all (fun e => userinfoRune e.2)

/-- `go!"http"` and `go!"https"`, the schemes with strict colons. -/
def strictScheme (scheme : GoString) : Bool :=
  decide (scheme = go!"http" ∨ scheme = go!"https")

/-- `parseHost`'s end: `unescape(host, encodeHost)`. -/
def hostTail (host : GoString) : URes GoString :=
  match unescapeF host mHost with
  | .ok t => .ok t
  | .error _ => .err

/-- `parseHost(scheme, host)`: the host, or an error; `excluded` for an IP literal (a host whose last
`[` is its first byte) and for an `http`/`https` host with two colons or more. -/
def parseHostF (scheme host : GoString) : URes GoString :=
  let ob := strings.lastIndex host go!"["
  if ob > 0 then .err
  else if ob = 0 then .excluded
  else
    let i := internal.bytealg.index host go!":"
    let pre : URes Unit :=
      if i = -1 then .ok ()
      else
        let lc := strings.lastIndex host go!":"
        if lc ≠ i ∧ strictScheme scheme then .excluded
        else if validOptionalPortF (host.drop (if lc ≠ i then lc.toNat else i.toNat)) then .ok ()
        else .err
    pre.bind fun _ => hostTail host

/-- A user's information (`Userinfo`'s fields: `username`, `password`, `passwordSet`). -/
abbrev UserRec := GoString × GoString × Bool

/-- `parseAuthority`'s end, for the user information `ui` before the last `@` and the parsed host. -/
def userPart (ui host : GoString) : URes (Option UserRec × GoString) :=
  if validUserinfoF ui = false then .err
  else if ¬ go!":" <:+: ui then
    match unescapeF ui mUserPassword with
    | .ok u => .ok (some (u, [], false), host)
    | .error _ => .err
  else
    let c := internal.stringslite.cut ui go!":"
    match unescapeF c.1 mUserPassword, unescapeF c.2.1 mUserPassword with
    | .ok u, .ok p => .ok (some (u, p, true), host)
    | _, _ => .err

/-- `parseAuthority(scheme, authority)`: the user (`none` for no `@`) and the host. -/
def parseAuthorityF (scheme authority : GoString) : URes (Option UserRec × GoString) :=
  let i := strings.lastIndex authority go!"@"
  (parseHostF scheme (if i < 0 then authority else authority.drop (i.toNat + 1))).bind fun host =>
    if i < 0 then .ok (none, host) else userPart (authority.take i.toNat) host

/-- `URL.setPath(p)`/`setFragment(f)` in mode `mode`: the decoded string and the raw form kept (`""`
when it is the default encoding), or `none` for an error. -/
def setRawF (p : GoString) (mode : w8) : Option (GoString × GoString) :=
  match unescapeF p mode with
  | .ok d => some (d, if p = escapeF d mode then [] else p)
  | .error _ => none

/-- A parsed URL: `URL`'s fields but `User`, and the user. -/
structure URLRec where
  scheme : GoString := []
  opaque' : GoString := []
  user : Option UserRec := none
  host : GoString := []
  path : GoString := []
  fragment : GoString := []
  rawQuery : GoString := []
  rawPath : GoString := []
  rawFragment : GoString := []
  forceQuery : Bool := false
  omitHost : Bool := false

/-- The Go value of a parsed URL whose `User` field is `ul`. -/
def URLRec.val (r : URLRec) (ul : Loc) : URL :=
  URL.mk r.scheme r.opaque' ul r.host r.path r.fragment r.rawQuery r.rawPath r.rawFragment
    r.forceQuery r.omitHost

/-- `parse`'s end: `setPath(rest)` on `r`. -/
def withPath (r : URLRec) (rest : GoString) : URes URLRec :=
  match setRawF rest mPath with
  | some (p, rp) => .ok { r with path := p, rawPath := rp }
  | none => .err

/-- `parse`'s query split of what follows the scheme: the rest, `RawQuery` and `ForceQuery`. -/
def queryOf (rest0 : GoString) : GoString × GoString × Bool :=
  if go!"?" <:+ rest0 ∧ strings.count rest0 go!"?" = 1 then (rest0.dropLast, [], true)
  else let c := internal.stringslite.cut rest0 go!"?"; (c.1, c.2.1, false)

/-- `parse(rawURL, false)` after the query split `q`, the scheme being `sch`. -/
def parseRest (sch : GoString) (q : GoString × GoString × Bool) : URes URLRec :=
  let rest := q.1
  let r : URLRec := { scheme := sch, rawQuery := q.2.1, forceQuery := q.2.2 }
  if ¬ go!"/" <+: rest ∧ sch ≠ [] then .ok { r with opaque' := rest }
  else if ¬ go!"/" <+: rest ∧ go!":" <:+: (internal.stringslite.cut rest go!"/").1 then .err
  else if (sch ≠ [] ∨ ¬ go!"///" <+: rest) ∧ go!"//" <+: rest then
    let authority := rest.drop 2
    let j := internal.bytealg.index authority go!"/"
    let a := if j ≥ 0 then authority.take j.toNat else authority
    let rest' := if j ≥ 0 then authority.drop j.toNat else []
    (parseAuthorityF sch a).bind fun uh =>
      withPath { r with user := uh.1, host := uh.2 } rest'
  else withPath { r with omitHost := decide (sch ≠ [] ∧ go!"/" <+: rest) } rest

/-- `parse(rawURL, false)`. -/
def parseF (raw : GoString) : URes URLRec :=
  if containsCTL raw then .err
  else if raw = go!"*" then .ok { path := go!"*" }
  else
    match getSchemeF raw with
    | none => .err
    | some (sch0, rest0) => parseRest (lowerAscii sch0) (queryOf rest0)

/-- `url.Parse(rawURL)`: `parse` of what precedes the first `#`, then `setFragment` of what follows
it, if anything does. -/
def parseURL (raw : GoString) : URes URLRec :=
  let c := internal.stringslite.cut raw go!"#"
  (parseF c.1).bind fun r =>
    if c.2.1 = [] then .ok r
    else match setRawF c.2.1 mFragment with
      | some (f, rf) => .ok { r with fragment := f, rawFragment := rf }
      | none => .err

/-- **`url.Parse.spec`'s premise**: the parse reaches no excluded branch (no IP-literal host, no
`http`/`https` host of two colons or more). Decidable for a given string. -/
def parseOk (raw : GoString) : Prop := (parseURL raw).isExcluded = false

end defs

section iprops
open Iris Iris.BI
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The `*Userinfo` `ul` of a parsed URL whose user is `u`: `nil` for none, else a `Userinfo` with
`u`'s fields. -/
def userAt (ul : Loc) : Option UserRec → IProp GF
  | none => iprop(⌜ul = null⌝)
  | some (n, p, b) => iprop(ul ↦ Userinfo.mk n p b)

end iprops

section lemmas

theorem lastIndexFrom_bounds (s sep : GoString) :
    ∀ j, -1 ≤ strings.lastIndexFrom s sep j ∧ strings.lastIndexFrom s sep j ≤ j
  | 0 => by unfold strings.lastIndexFrom; split <;> omega
  | j + 1 => by
    unfold strings.lastIndexFrom
    split
    · omega
    · have := lastIndexFrom_bounds s sep j; omega

/-- `strings.lastIndex` is `-1` or an index of `s` (or `len(s)`). -/
theorem lastIndex_bounds (s sep : GoString) :
    -1 ≤ strings.lastIndex s sep ∧ strings.lastIndex s sep ≤ s.length :=
  lastIndexFrom_bounds s sep s.length

theorem lastIndexFrom_found (s sep : GoString) :
    ∀ j, 0 ≤ strings.lastIndexFrom s sep j →
      sep <+: s.drop (strings.lastIndexFrom s sep j).toNat
  | 0, h => by
    unfold strings.lastIndexFrom at h ⊢
    split
    · simpa using (by assumption : sep <+: s)
    · rename_i hn; rw [if_neg hn] at h; omega
  | j + 1, h => by
    unfold strings.lastIndexFrom at h ⊢
    split
    · rename_i hy; simpa using hy
    · rename_i hn; rw [if_neg hn] at h; exact lastIndexFrom_found s sep j h

/-- Where `strings.lastIndex` finds `sep`, `sep` occurs. -/
theorem lastIndex_found (s sep : GoString) (h : 0 ≤ strings.lastIndex s sep) :
    sep <+: s.drop (strings.lastIndex s sep).toNat :=
  lastIndexFrom_found s sep s.length h

end lemmas

end net.url

end Perennial
