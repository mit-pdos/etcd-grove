/-
The JSON the encoding/json model writes for `version.Versions` (#85, 2026-12-04): jsongen's
same-package `jenc_Versions` (generated into `json_model_gen.go` by `etc/goose.py`'s
`jsonmodel_roots`; `notes/json-codecs-85.md`) as a Lean function of the value: the three members
`etcdserver`, `etcdcluster`, `storage` (no `omitempty`: always written), each a JSON string. The
claim that these are real encoding/json's bytes is jsongen's (tested by
`examples/models/jsonetcd`). Pure.
-/
module

public import Net.Proof.models_lab.jsoncodec.Quote
public import Net.Proof.models_lab.jsoncodec.Scan.Def
public import Code.go_etcd_io.etcd.api.v3.version

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open models_lab.jsoncodec

section json
variable [GooseExts]

/-- **`json.Marshal` of a `Versions`** (value or pointer). -/
def version.versionsJson (v : go_etcd_io.etcd.api.v3.version.Versions) : List w8 :=
  [W8 123] ++ go!"\"etcdserver\":" ++ jsonQuote v.Server' ++ go!",\"etcdcluster\":" ++
    jsonQuote v.Cluster' ++ go!",\"storage\":" ++ jsonQuote v.Storage' ++ [W8 125]

/-- **What a member may answer at `/version`** (#102 item 11, 2026-12-22): the JSON of a `Versions` of this build's
server version (`serveVersion`; a prefix of it, as a write may be cut short), or a body that is no JSON object (an
error's, the mux's). What `getVersion` decodes from such an answer, whose status it does not read, has this build's
server version or none. -/
def version.versionsBodyOk (w : List w8) : Prop :=
  (w.dropWhile JsonScan.spB).head? ≠ some (W8 123) ∨
    ∃ v : go_etcd_io.etcd.api.v3.version.Versions, v.Server' = go!"3.8.0-alpha.0" ∧ w <+: version.versionsJson v

end json

end EtcdGrove
end Perennial
