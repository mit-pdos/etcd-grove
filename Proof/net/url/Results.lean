/-
net/url's proofs, each instantiated with its callees' results (a `Results.lean`, not a `Link.lean`: no
`etc/gen-link.py` mode covers net/url). The escaping functions (phase 7 S5, 2026-11-24; until
2026-12-02 linked in `Net/Proof/net/http/Results.lean`, which now imports this module) and `url.Parse`
with its callees (mit-pdos/etcd-grove#81 D5, 2026-12-02), over Perennial's `strings`, `errors` and
`fmt` and the trust-boundary axiom `strings.ToLower.wp_proof` (`Proof/strings/ToLower.lean`).

`#print axioms` on a result is its trust base.
-/
module

public import Proof.net.url.shouldEscape
public import Proof.net.url.ishex
public import Proof.net.url.unhex
public import Proof.net.url.validEncoded
public import Proof.net.url.escape
public import Proof.net.url.unescape
public import Proof.net.url.PathUnescape
public import Proof.net.url.URL__EscapedPath
public import Proof.net.url.URL__String
public import Proof.net.url.Userinfo__Username
public import Proof.net.url.Userinfo__Password
public import Proof.net.url.stringContainsCTLByte
public import Proof.net.url.getScheme
public import Proof.net.url.User
public import Proof.net.url.UserPassword
public import Proof.net.url.validOptionalPort
public import Proof.net.url.validUserinfo
public import Proof.net.url.parseHost
public import Proof.net.url.parseAuthority
public import Proof.net.url.URL__setPath
public import Proof.net.url.URL__setFragment
public import Proof.net.url.parse
public import Proof.net.url.Parse
public import Proof.strings.ToLower
public import Perennial.Proof.strings.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.fmt.Link

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI

namespace net.url

section url
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.url.Assumptions]

theorem shouldEscape.wp : shouldEscape.spec (GF := GF) (hG := hG) := shouldEscape.wp_proof
theorem ishex.wp : ishex.spec (GF := GF) (hG := hG) := ishex.wp_proof
theorem unhex.wp : unhex.spec (GF := GF) (hG := hG) := unhex.wp_proof
theorem validEncoded.wp : validEncoded.spec (GF := GF) (hG := hG) :=
  validEncoded.wp_proof shouldEscape.wp
theorem escape.wp : escape.spec (GF := GF) (hG := hG) := escape.wp_proof shouldEscape.wp
theorem stringContainsCTLByte.wp : stringContainsCTLByte.spec (GF := GF) (hG := hG) :=
  stringContainsCTLByte.wp_proof
theorem User.wp : User.spec (GF := GF) (hG := hG) := User.wp_proof
theorem UserPassword.wp : UserPassword.spec (GF := GF) (hG := hG) := UserPassword.wp_proof
theorem validOptionalPort.wp : validOptionalPort.spec (GF := GF) (hG := hG) :=
  validOptionalPort.wp_proof
theorem validUserinfo.wp : validUserinfo.spec (GF := GF) (hG := hG) := validUserinfo.wp_proof
theorem Userinfo.Username.wp : Userinfo.Username.spec (GF := GF) (hG := hG) := Userinfo.Username.wp_proof
theorem Userinfo.Password.wp : Userinfo.Password.spec (GF := GF) (hG := hG) := Userinfo.Password.wp_proof

variable [package_sem_strings : _root_.Perennial.strings.Assumptions]

theorem unescape.wp : unescape.spec (GF := GF) (hG := hG) :=
  unescape.wp_proof ishex.wp unhex.wp shouldEscape.wp strings.Builder.wp_Grow strings.Builder.wp_WriteByte
    strings.Builder.wp_String

theorem PathUnescape.wp : PathUnescape.spec (GF := GF) (hG := hG) :=
  PathUnescape.wp_proof unescape.wp

theorem URL.EscapedPath.wp : URL.EscapedPath.spec (GF := GF) (hG := hG) :=
  URL.EscapedPath.wp_proof unescape.wp escape.wp validEncoded.wp

/-- (etcd-grove#94 pinH H1v, 2026-12-16) `URL.String` of a URL with a scheme, no user, opaque part or
fragment. -/
theorem URL.String.wp : URL.String.spec (GF := GF) (hG := hG) :=
  URL.String.wp_proof Userinfo.Username.wp Userinfo.Password.wp escape.wp URL.EscapedPath.wp
    strings.Builder.wp_Grow strings.Builder.wp_WriteByte strings.Builder.wp_WriteString
    strings.Builder.wp_Len strings.Builder.wp_String

theorem URL.setPath.wp : URL.setPath.spec (GF := GF) (hG := hG) :=
  URL.setPath.wp_proof unescape.wp escape.wp

theorem URL.setFragment.wp : URL.setFragment.spec (GF := GF) (hG := hG) :=
  URL.setFragment.wp_proof unescape.wp escape.wp

end url

/-! ### `url.Parse` (#81 D5, 2026-12-02) -/

section parse
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.url.Assumptions]
variable [package_sem_strings : _root_.Perennial.strings.Assumptions]
variable [package_sem_errors : _root_.Perennial.errors.Assumptions]
variable [package_sem_fmt : _root_.Perennial.fmt.Assumptions]

theorem getScheme.wp : getScheme.spec (GF := GF) (hG := hG) :=
  getScheme.wp_proof _root_.Perennial.errors.wp_New

theorem parseHost.wp : parseHost.spec (GF := GF) (hG := hG) :=
  parseHost.wp_proof _root_.Perennial.strings.wp_LastIndex _root_.Perennial.strings.wp_Index
    _root_.Perennial.errors.wp_New _root_.Perennial.fmt.wp_Errorf validOptionalPort.wp unescape.wp

theorem parseAuthority.wp : parseAuthority.spec (GF := GF) (hG := hG) :=
  parseAuthority.wp_proof _root_.Perennial.strings.wp_LastIndex _root_.Perennial.strings.wp_Contains
    _root_.Perennial.strings.wp_Cut _root_.Perennial.errors.wp_New parseHost.wp validUserinfo.wp
    unescape.wp User.wp UserPassword.wp

theorem parse.wp : parse.spec (GF := GF) (hG := hG) :=
  parse.wp_proof stringContainsCTLByte.wp getScheme.wp EtcdGrove.strings.ToLower.wp_proof
    _root_.Perennial.strings.wp_HasPrefix _root_.Perennial.strings.wp_HasSuffix
    _root_.Perennial.strings.wp_Count _root_.Perennial.strings.wp_Cut
    _root_.Perennial.strings.wp_Contains _root_.Perennial.strings.wp_Index
    _root_.Perennial.errors.wp_New parseAuthority.wp URL.setPath.wp

theorem Parse.wp : Parse.spec (GF := GF) (hG := hG) :=
  Parse.wp_proof _root_.Perennial.strings.wp_Cut parse.wp URL.setFragment.wp

end parse

end net.url

#print axioms Perennial.net.url.Parse.wp
#print axioms Perennial.net.url.PathUnescape.wp
#print axioms Perennial.net.url.URL.String.wp

end Perennial
