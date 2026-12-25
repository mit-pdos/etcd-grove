/-
`cmux.HTTP1()` (`matchers.go`): **among clients that speak HTTP/2, it matches none** (`cmux.prefaceOk`, of all that is sent): the
first line, `PRI * HTTP/2.0`, is of version 2, and none of its prefixes parses as version 1. So the listener of
`Match(HTTP1())` delivers no connection (`cmux.muxAccepted` with `False`). Of other clients it says nothing: `V` is fixed.

A client may stop anywhere, by closing or a reset (while it is silent the matcher waits): `ReadLine` returns a line cut by an
error like a whole one, and the matcher answers from it (`"PRI * HTTP/2.0"` without the end of the line too). A line that, with its end, is longer than the
4096 bytes read never matches.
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
