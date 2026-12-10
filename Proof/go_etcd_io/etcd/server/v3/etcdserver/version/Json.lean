/-
The JSON the encoding/json model writes for the server's `version.DowngradeInfo` (cluster-writers,
2026-12-08, the `Versions` precedent, #85): jsongen's same-package `jenc_DowngradeInfo` (generated into
`json_model_gen.go` by `etc/goose.py`'s `jsonmodel_roots`) as a Lean function of the value: the members
`target-version` (a JSON string) and `enabled` (a JSON boolean), no `omitempty`. The claim that these are
real encoding/json's bytes is jsongen's. Pure.
-/
module

public import Net.Proof.models_lab.jsoncodec.Quote
public import Code.go_etcd_io.etcd.server.v3.etcdserver.version

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open models_lab.jsoncodec

section json
variable [GooseExts]

/-- **`json.Marshal` of a `DowngradeInfo`** (value or pointer). -/
def version.downgradeJson (v : go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo) : List w8 :=
  [W8 123] ++ go!"\"target-version\":" ++ jsonQuote v.TargetVersion' ++ go!",\"enabled\":" ++
    (if v.Enabled' then (go!"true" : List w8) else go!"false") ++ [W8 125]

end json

end EtcdGrove
end Perennial
