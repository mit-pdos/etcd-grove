// Package encinj attacks the draft injectivity laws of the opaque encodings kvEncode (mvccpb.KeyValue),
// userEncode (authpb.User), roleEncode (authpb.Role): it enumerates values that differ only in the
// corners protobuf might conflate (proto3 zero-value elision, nil vs empty, an empty vs absent
// sub-message, unknown fields, negative enums, repeated empty messages) and panics if two values that
// the Lean model distinguishes marshal to the same bytes, or if Unmarshal does not give the value back.
package encinj

import (
	"fmt"
	"testing"

	"go.etcd.io/etcd/api/v3/authpb"
	"go.etcd.io/etcd/api/v3/mvccpb"
	"google.golang.org/protobuf/proto"
)

var bss = [][]byte{nil, {}, []byte("a"), {0}, []byte("ab")}
var i64s = []int64{0, 1, -1, 1 << 62, -(1 << 63)}

// model of EtcdKv: byte fields as strings (nil and empty are one GoString)
func kvModel(kv *mvccpb.KeyValue) string {
	return fmt.Sprintf("%q|%d|%d|%d|%q|%d", kv.Key, kv.CreateRevision, kv.ModRevision, kv.Version, kv.Value, kv.Lease)
}

func TestKvEncodeInjective(t *testing.T) {
	seen := map[string]string{}
	n := 0
	for _, k := range bss {
		for _, v := range bss {
			for _, c := range i64s {
				for _, m := range i64s {
					for _, ver := range i64s {
						for _, l := range i64s {
							kv := &mvccpb.KeyValue{Key: k, Value: v, CreateRevision: c, ModRevision: m, Version: ver, Lease: l}
							b, err := proto.Marshal(kv)
							if err != nil {
								t.Fatal(err)
							}
							mod := kvModel(kv)
							if o, ok := seen[string(b)]; ok && o != mod {
								panic(fmt.Sprintf("kvEncode collision: %s vs %s", o, mod))
							}
							seen[string(b)] = mod
							var d mvccpb.KeyValue
							if err := proto.Unmarshal(b, &d); err != nil || kvModel(&d) != mod {
								panic(fmt.Sprintf("kv round trip: %s -> %v %v", mod, kvModel(&d), err))
							}
							n++
						}
					}
				}
			}
		}
	}
	t.Logf("%d KeyValues, %d distinct model values, %d distinct encodings", n, len(uniq(seen)), len(seen))
}

func uniq(m map[string]string) map[string]bool {
	u := map[string]bool{}
	for _, v := range m {
		u[v] = true
	}
	return u
}

// model of UserRec: name, password, roles, noPassword, optsUF (none | some bytes)
func userModel(u *authpb.User) string {
	opts := "none"
	np := false
	if u.Options != nil {
		opts = fmt.Sprintf("some %q", []byte(u.Options.ProtoReflect().GetUnknown()))
		np = u.Options.NoPassword
	}
	return fmt.Sprintf("%q|%q|%q|%v|%s", u.Name, u.Password, u.Roles, np, opts)
}

// unknown-field byte strings valid for UserAddOptions (ufWire: field 1 only with a wire type other
// than varint, or another field number)
var optUFs = [][]byte{nil, {0x0a, 0x00}, {0x10, 0x00}, {0x10, 0x01}, {0x0d, 0, 0, 0, 0}, {0x12, 0x01, 0x08}}

func TestUserEncodeInjective(t *testing.T) {
	seen := map[string]string{}
	n := 0
	roless := [][]string{nil, {}, {""}, {"a"}, {"a", "b"}, {"", ""}}
	for _, name := range bss {
		for _, pw := range bss[:3] {
			for _, roles := range roless {
				for oi := -1; oi < len(optUFs); oi++ {
					for _, np := range []bool{false, true} {
						u := &authpb.User{Name: name, Password: pw, Roles: roles}
						if oi >= 0 {
							u.Options = &authpb.UserAddOptions{NoPassword: np}
							if optUFs[oi] != nil {
								u.Options.ProtoReflect().SetUnknown(optUFs[oi])
							}
						} else if np {
							continue // npOk: NoPassword needs an Options message
						}
						b, err := proto.Marshal(u)
						if err != nil {
							t.Fatal(err)
						}
						mod := userModel(u)
						if o, ok := seen[string(b)]; ok && o != mod {
							panic(fmt.Sprintf("userEncode collision: %s vs %s", o, mod))
						}
						seen[string(b)] = mod
						var d authpb.User
						if err := proto.Unmarshal(b, &d); err != nil || userModel(&d) != mod {
							panic(fmt.Sprintf("user round trip: %s -> %s %v", mod, userModel(&d), err))
						}
						n++
					}
				}
			}
		}
	}
	t.Logf("%d Users, %d distinct model values, %d distinct encodings", n, len(uniq(seen)), len(seen))
}

func roleModel(r *authpb.Role) string {
	s := fmt.Sprintf("%q", r.Name)
	for _, p := range r.KeyPermission {
		s += fmt.Sprintf("|%d,%q,%q", int32(p.PermType), p.Key, p.RangeEnd)
	}
	return s
}

func TestRoleEncodeInjective(t *testing.T) {
	seen := map[string]string{}
	n := 0
	tys := []authpb.Permission_Type{0, 1, 2, -1, 7, -(1 << 31)}
	var perms []*authpb.Permission
	for _, ty := range tys {
		for _, k := range bss[:3] {
			for _, re := range bss[:3] {
				perms = append(perms, &authpb.Permission{PermType: ty, Key: k, RangeEnd: re})
			}
		}
	}
	for _, name := range bss {
		lists := [][]*authpb.Permission{nil, {}}
		for _, p := range perms {
			lists = append(lists, []*authpb.Permission{p})
			lists = append(lists, []*authpb.Permission{p, perms[0]})
			lists = append(lists, []*authpb.Permission{perms[0], p})
		}
		for _, ps := range lists {
			r := &authpb.Role{Name: name, KeyPermission: ps}
			b, err := proto.Marshal(r)
			if err != nil {
				t.Fatal(err)
			}
			mod := roleModel(r)
			if o, ok := seen[string(b)]; ok && o != mod {
				panic(fmt.Sprintf("roleEncode collision: %s vs %s", o, mod))
			}
			seen[string(b)] = mod
			var d authpb.Role
			if err := proto.Unmarshal(b, &d); err != nil || roleModel(&d) != mod {
				panic(fmt.Sprintf("role round trip: %s -> %s %v", mod, roleModel(&d), err))
			}
			n++
		}
	}
	t.Logf("%d Roles, %d distinct model values, %d distinct encodings", n, len(uniq(seen)), len(seen))
}
