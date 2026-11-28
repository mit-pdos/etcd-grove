/- Lean-first (no Rocq counterpart).

`hraftnet.AddrOk(a)`'s spec (the hraft kit's deployment check, notes/dsv-hraft.md, "The
deployment"): exactly the net extension's `addrOk a` (`GooseLang/Ext/Net/Impl.lean`). The code is
etcd/dist's `deployment.AddrOk`, copied verbatim; its spec there has the premise
`a.length + 1 < 2 ^ 63` (its first loop runs `i` up to `len(a)` inclusive), which this one does not
need: `len(a)` of a string is at most `maxAddr` (`wp_string_len_maxAddr`), and `WellFormed` calls
`AddrOk` on addresses of any length.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Addrs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet

/-- See the file header. -/
abbrev github_com.hashicorp.raft.examples.hraftnet.AddrOk.spec : Prop :=
  ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet }}
    (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.AddrOk)) (Val #a))
  {{ RET #(Net.addrOk a); True }}

end spec

end Perennial
