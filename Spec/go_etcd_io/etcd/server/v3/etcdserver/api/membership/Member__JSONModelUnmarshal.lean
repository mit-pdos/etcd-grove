/-
`(*Member).JSONModelUnmarshal(data, v)` (jsongen's same-package method, membership's
`json_model_gen.go`; the encoding/json model's element dispatch calls it for each `T` of a `**Member`
or a slice of `*Member`), **total** (json-member2, 2026-12-04): on any bytes whose decoding does not get
stuck (`membership.memNoStuck`: jsongen's decoder is stuck on a non-empty array into a URL list already
set, a repeated URL key), into a `Member` `*p` with nil URL slices: bytes that are not one valid JSON
value give an error and leave `*p`; valid bytes give the state `membership.memRunT` decodes
(`membership.memDecPostT`: the fields, the URL lists, nil where the bytes left them nil), and no error
exactly when that decoding recorded none (a value of the wrong kind or out of range). `isPkgInit
membership` (`FoldEq`'s `strings`). (Until json-member2: `memDecode`'s subset, no error, `memDecPost`.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMemberT
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Init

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
abbrev membership.Member.JSONModelUnmarshal.spec : Prop :=
  ∀ (jr : Loc) (data : GoSlice) (dq : DFrac) (bs : List w8) (p : Loc) (v : membership.Member),
  v.RaftAttributes'.PeerURLs' = slice.nil → v.Attributes'.ClientURLs' = slice.nil →
  membership.memNoStuck (membership.memberM0 v) bs →
  {{ (isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      data ↦*{dq} bs ∗ p ↦ v : IProp GF) }}
    (App (App (Val (jr @!! go.GoType.PointerType membership.Member.ty
        @!! go!"JSONModelUnmarshal")) (Val #data))
      (Val #(interface.mkOk (go.GoType.PointerType membership.Member.ty) #p)))
  {{ (err : GoInterface), RET #err; data ↦*{dq} bs ∗
      ((⌜¬ membership.memValid bs ∧ err ≠ GoInterface.nil⌝ ∗ p ↦ v) ∨
       (⌜membership.memValid bs⌝ ∗ ∃ st, ⌜membership.memRunT (membership.memberM0 v) bs = some st ∧
          (err = GoInterface.nil ↔ st.err = false)⌝ ∗ membership.memDecPostT p st)) }}

end spec

end EtcdGrove
end Perennial
