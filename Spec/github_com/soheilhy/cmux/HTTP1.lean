/-
`cmux.HTTP1()` (`matchers.go`): **among clients that speak HTTP/2, it matches none** (`cmux.prefaceOk`, of all that is sent): the
first line, `PRI * HTTP/2.0`, is of version 2, and none of its prefixes parses as version 1. So the listener of
`Match(HTTP1())` delivers no connection (`cmux.muxAccepted` with `False`). Of other clients it says nothing: `V` is fixed.

No proof yet: it needs `bufio.(*Reader).ReadLine` and `http.ParseHTTPVersion`, which are names only.
-/
module

public import Proof.github_com.soheilhy.cmux.PrefaceDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev cmux.HTTP1.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux }}
    (App (Val (@! cmux.HTTP1)) (Val #()))
  {{ (f : cmux.Matcher), RET #f; cmux.matcherOk f cmux.prefaceOk (fun _ => False) }}

end spec

end EtcdGrove
end Perennial
