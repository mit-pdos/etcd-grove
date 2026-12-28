package main

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"sort"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// -options pkg/path.Struct.Field=FUNC,... (with -whole and -calls or -vars-of): in what a root reaches and in the package initializers,
// is every Struct made with a Field that is a slice literal holding a result of FUNC? Examples: every clientv3.Config has
// DialOptions: []grpc.DialOption{grpc.WithNoProxy()}. A Struct copied whole counts where it was made; one that is made without
// the field, or a store of anything else to the field, or its address used otherwise, fails the root. A Struct that is a zero field
// or element of something else is not seen, nor is a later store to an element of the slice loaded from Field.
// -except FUNC,...: one made without the field in FUNC does not count (it is printed).
//
// -callers FUNC=CALLER,... (the same modes): of what a root reaches, only CALLER calls FUNC, and nothing uses FUNC as a value.
type option struct {
	name string
	t    types.Type
	i    int
	f    *ssa.Function
}

var options []option
var callers [][2]*ssa.Function

func (a *analysis) parseOptions(byName map[string]*ssa.Function, opts, calls []string) bool {
	for _, s := range opts {
		n, f, _ := strings.Cut(s, "=")
		t, i := a.lookupField(n)
		if t == nil || byName[f] == nil {
			fmt.Println("no such field or function:", s)
			return false
		}
		options = append(options, option{s, t, i, byName[f]})
	}
	for _, s := range calls {
		f, g, _ := strings.Cut(s, "=")
		if byName[f] == nil || byName[g] == nil {
			fmt.Println("no such function:", s)
			return false
		}
		callers = append(callers, [2]*ssa.Function{byName[f], byName[g]})
	}
	return true
}

// literalWith: v is a slice literal with a result of f in it.
func literalWith(v ssa.Value, f *ssa.Function) bool {
	s, ok := v.(*ssa.Slice)
	if !ok {
		return false
	}
	arr, ok := s.X.(*ssa.Alloc)
	if !ok {
		return false
	}
	for _, r := range *s.Referrers() {
		switch r.(type) {
		case *ssa.Store, *ssa.DebugRef: // into the field; any other use may change an element
		default:
			return false
		}
	}
	found := false
	for _, r := range *arr.Referrers() {
		switch r := r.(type) {
		case *ssa.Slice, *ssa.DebugRef:
		case *ssa.IndexAddr:
			for _, u := range *r.Referrers() {
				st, ok := u.(*ssa.Store)
				if !ok || st.Addr != ssa.Value(r) {
					return false
				}
				if c, ok := st.Val.(*ssa.Call); ok && c.Call.StaticCallee() == f {
					found = true
				}
			}
		default:
			return false
		}
	}
	return found
}

// checkOptions prints what does not fit for the root followed last, and returns whether all does.
func (a *analysis) checkOptions(root string, except []string) bool {
	ran := map[*ssa.Function]bool{}
	for f := range a.last.reached {
		ran[f] = true
	}
	for f := range a.inits {
		ran[f] = true
	}
	ok := true
	for _, o := range options {
		var good, bad []string
		for f := range ran {
			for _, b := range f.Blocks {
				for _, in := range b.Instrs {
					at := fmt.Sprintf("%s (%s)", f, a.prog.Fset.Position(in.Pos()))
					for _, op := range in.Operands(nil) {
						if c, isC := (*op).(*ssa.Const); isC && types.Identical(c.Type(), o.t) {
							bad = append(bad, "a zero one: "+at)
						}
					}
					switch in := in.(type) {
					case *ssa.Alloc:
						if !types.Identical(in.Type().(*types.Pointer).Elem(), o.t) {
							continue
						}
						copied, set := false, false
						for _, r := range *in.Referrers() {
							switch r := r.(type) {
							case *ssa.Store:
								copied = copied || r.Addr == ssa.Value(in)
							case *ssa.FieldAddr:
								if r.Field == o.i {
									for _, u := range *r.Referrers() {
										if st, ok := u.(*ssa.Store); ok && st.Addr == ssa.Value(r) && st.Block() == in.Block() {
											set = true
										}
									}
								}
							}
						}
						if set {
							good = append(good, at)
						} else if !copied && slices.Contains(except, f.String()) {
							good = append(good, "EXCEPTED: made without it: "+at)
						} else if !copied {
							bad = append(bad, "made without it: "+at)
						}
					case *ssa.FieldAddr:
						if in.Field != o.i || !types.Identical(in.X.Type().Underlying().(*types.Pointer).Elem(), o.t) {
							continue
						}
						for _, u := range *in.Referrers() {
							switch u := u.(type) {
							case *ssa.Store:
								if u.Addr != ssa.Value(in) || !literalWith(u.Val, o.f) {
									bad = append(bad, "stores something else: "+at)
								}
							case *ssa.UnOp:
								if u.Op != token.MUL {
									bad = append(bad, "uses its address: "+at)
								}
							case *ssa.DebugRef:
							default:
								bad = append(bad, "uses its address: "+at)
							}
						}
					}
				}
			}
		}
		sort.Strings(good)
		sort.Strings(bad)
		if len(bad) == 0 {
			fmt.Printf("%s: checked: every one made has %s, but the excepted: %d\n", root, o.name, len(good))
		} else {
			ok = false
			fmt.Printf("%s: NOT SO: %s\n", root, o.name)
		}
		for _, l := range append(good, bad...) {
			fmt.Println("   ", l)
		}
	}
	for _, c := range callers {
		var bad []string
		n := 0
		for f := range ran {
			for _, b := range f.Blocks {
				for _, in := range b.Instrs {
					for i, op := range in.Operands(nil) {
						if *op != ssa.Value(c[0]) {
							continue
						}
						call, isCall := in.(ssa.CallInstruction)
						if isCall && i == 0 && call.Common().StaticCallee() == c[0] && f == c[1] {
							n++
						} else {
							bad = append(bad, fmt.Sprintf("%s (%s)", f, a.prog.Fset.Position(in.Pos())))
						}
					}
				}
			}
		}
		if len(bad) == 0 {
			fmt.Printf("%s: checked: only %s calls %s (%d)\n", root, c[1], c[0], n)
			continue
		}
		ok = false
		sort.Strings(bad)
		fmt.Printf("%s: NOT SO: also called or used, %s, in\n    %s\n", root, c[0], strings.Join(bad, "\n    "))
	}
	return ok
}
