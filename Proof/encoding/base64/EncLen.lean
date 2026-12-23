/-
The length of base64's encoding: at most twice the data's and 4 (2026-12-23, #91: the size of the request `EtcdServer.UserAdd`
marshals, whose hash is one). Lean-first.
-/
module

public import Proof.encoding.base64.Base

@[expose] public section

namespace Perennial
namespace encoding.base64

theorem b64Enc_length_le (alpha : List w8) (pad : Option w8) :
    ∀ d : List w8, (b64Enc alpha pad d).length ≤ 2 * d.length + 4
  | [] => by simp [b64Enc]
  | [_] => by cases pad <;> simp [b64Enc]
  | [_, _] => by cases pad <;> simp [b64Enc]
  | _ :: _ :: _ :: rest => by
    have := b64Enc_length_le alpha pad rest
    simp only [b64Enc, List.length_cons]; omega

theorem stdEnc_length_le (d : List w8) : (stdEnc d).length ≤ 2 * d.length + 4 := b64Enc_length_le _ _ d

end encoding.base64
end Perennial
