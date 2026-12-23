/-
The JSON the encoding/json model writes for a `storage.continueToken`: jsongen's same-package
`jenc_continueToken` (generated into `json_model_gen.go` by `etc/goose.py`'s `jsonmodel_roots`) as a
Lean function of the value: the members `v` (a JSON string), `rv` (an integer) and `start` (a JSON
string), always written (no `omitempty`). At the API version `EncodeContinue` passes it is
`encoding.json.tokJson` (`tokenJson_tokJson`). That these are real encoding/json's bytes is jsongen's
claim (tested by `examples/models/jsonetcd/jsonmodel_forks.py --module examples/k8s/etcd3`). Pure.
-/
module

public import Proof.encoding.json.Token
public import Code.k8s_io.apiserver.pkg.storage

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open models_lab.jsoncodec

section json
variable [GooseExts]

/-- **`json.Marshal` of a `continueToken`** (value or pointer). -/
def storage.tokenJson (t : k8s_io.apiserver.pkg.storage.continueToken) : List w8 :=
  [W8 123] ++ go!"\"v\":" ++ jsonQuote t.APIVersion' ++ go!",\"rv\":" ++
    decI64 t.ResourceVersion' ++ go!",\"start\":" ++ jsonQuote t.StartKey' ++ [W8 125]

theorem storage.tokenJson_tokJson (t : k8s_io.apiserver.pkg.storage.continueToken)
    (h : t.APIVersion' = go!"meta.k8s.io/v1") :
    storage.tokenJson t = encoding.json.tokJson t.ResourceVersion' t.StartKey' := by
  unfold storage.tokenJson encoding.json.tokJson; rw [h]

end json

end EtcdGrove
end Perennial
