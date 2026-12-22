/-
The JSON the encoding/json model writes for etcdhttp's `Health` (#102 item 9, 2026-12-22): jsongen's same-package
`jenc_Health` (generated into `json_model_gen.go` by `etc/goose.py`'s `jsonmodel_roots`) as a Lean function of the
value: the members `health` and `reason` (no `omitempty`: always written), each a JSON string. Pure.
-/
module

public import Net.Proof.models_lab.jsoncodec.Quote
public import Code.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open models_lab.jsoncodec

section json
variable [GooseExts]

/-- **`json.Marshal` of a `Health`**. -/
def etcdhttp.healthJson (h : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health) : List w8 :=
  [W8 123] ++ go!"\"health\":" ++ jsonQuote h.Health' ++ go!",\"reason\":" ++ jsonQuote h.Reason' ++ [W8 125]

end json

end EtcdGrove
end Perennial
