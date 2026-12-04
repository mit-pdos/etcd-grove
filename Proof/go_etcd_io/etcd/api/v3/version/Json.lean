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

end json

end EtcdGrove
end Perennial
