package main

import (
	"fmt"
	"go/types"
	"slices"
	"sort"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// The third check, -calls FUNC,... -stores pkg/path.Struct.Field,...: does a root reach one of the functions, or a function
// that writes one of the fields? A write is a store through the field's address, a store of a whole Struct converted from
// another type, and any use of the field's address but a load (the address then goes out of sight). A Struct copied whole
// (from memory, a parameter or a result) has its field written where it was built, which counts there. -except names functions whose writes do not count for a root (they are printed). For a root both must be absent; a control must reach
// one. A closure is made only by the function it is written in, so one written in a function that neither the root nor any
// package initializer reaches does not count, though the call graph calls every function of its type; it is printed.
// Not seen: writes by reflection, unsafe or assembly.
func (a *analysis) runNames(byName map[string]*ssa.Function, calls, stores, roots, controls, except, cut []string) int {
	want := map[*ssa.Function]string{}
	for _, n := range calls {
		f := byName[n]
		if f == nil {
			fmt.Println("no such function:", n)
			return 2
		}
		want[f] = "is " + n
	}
	for _, n := range stores {
		ok := a.writers(n, want)
		if !ok {
			fmt.Println("no such field:", n)
			return 2
		}
	}
	inits := map[*ssa.Function]bool{}
	for _, p := range a.prog.AllPackages() {
		if f := p.Func("init"); f != nil && !inits[f] {
			parent, _ := a.reach(f)
			for g := range parent {
				inits[g] = true
			}
		}
	}
	status := 0
	for i, names := range [][]string{roots, controls} {
		a.cut = map[*ssa.Function]bool{}
		for _, n := range cut {
			if byName[n] == nil {
				fmt.Println("no such function:", n)
				return 2
			}
			if i == 0 {
				fmt.Println("roots are not followed into", n)
				a.cut[byName[n]] = true
			}
		}
		for _, n := range names {
			f := byName[n]
			if f == nil || f.Blocks == nil {
				fmt.Printf("%s: no such function with a body\n", n)
				return 2
			}
			parent, refl := a.reach(f)
			var hit []*ssa.Function
			for g := range parent {
				if want[g] == "" {
					continue
				}
				if p := g.Parent(); p != nil && !made(p, parent, inits) {
					fmt.Printf("%s: never made: %s, a closure of a function not reached\n", n, g)
				} else if i == 0 && slices.Contains(except, g.String()) {
					fmt.Printf("%s: excepted: %s %s\n", n, g, want[g])
				} else {
					hit = append(hit, g)
				}
			}
			sort.Slice(hit, func(i, j int) bool { return hit[i].String() < hit[j].String() })
			fmt.Printf("%s %s: reaches %d functions, %d of them named or writing a field\n", []string{"root", "control"}[i], n, len(parent), len(hit))
			for _, g := range hit {
				var p []string
				for h := g; h != nil; h = parent[h] {
					p = append([]string{h.String()}, p...)
				}
				fmt.Printf("    %s\n        %s\n", want[g], strings.Join(p, "\n        > "))
			}
			for _, r := range refl {
				fmt.Printf("    note: reflect call in %s\n", r)
			}
			if i == 0 && len(hit) > 0 || i == 1 && len(hit) == 0 {
				status = 1
			}
		}
	}
	fmt.Println(map[int]string{0: "OK: no root reaches one; every control does", 1: "FAILED"}[status])
	return status
}

// made: may a closure written in f exist when only the functions of parent and of inits ran?
func made(f *ssa.Function, parent map[*ssa.Function]*ssa.Function, inits map[*ssa.Function]bool) bool {
	_, ok := parent[f]
	return ok || inits[f]
}

// writers adds to want every function of the program that writes the field.
func (a *analysis) writers(name string, want map[*ssa.Function]string) bool {
	i := strings.LastIndex(name, ".")
	j := strings.LastIndex(name[:i], ".")
	p := a.prog.ImportedPackage(name[:j])
	if p == nil || p.Type(name[j+1:i]) == nil {
		return false
	}
	typ := p.Type(name[j+1 : i]).Type()
	st, ok := typ.Underlying().(*types.Struct)
	if !ok {
		return false
	}
	index := -1
	for k := 0; k < st.NumFields(); k++ {
		if st.Field(k).Name() == name[i+1:] {
			index = k
		}
	}
	if index < 0 {
		return false
	}
	for f := range a.fns {
		for _, b := range f.Blocks {
			for _, in := range b.Instrs {
				say := func(what string, at ssa.Instruction) {
					want[f] += fmt.Sprintf("%s %s at %s; ", what, name, a.prog.Fset.Position(at.Pos()))
				}
				switch in := in.(type) {
				case *ssa.FieldAddr:
					if in.Field != index || !types.Identical(in.X.Type().Underlying().(*types.Pointer).Elem(), typ) {
						continue
					}
					for _, r := range *in.Referrers() {
						switch r := r.(type) {
						case *ssa.UnOp, *ssa.DebugRef:
						case *ssa.Store:
							if r.Addr == in {
								say("writes", r)
							} else {
								say("stores the address of", r)
							}
						default:
							say("passes on the address of", r)
						}
					}
				case *ssa.Store:
					if types.Identical(in.Val.Type(), typ) {
						if v, ok := in.Val.(*ssa.ChangeType); ok { // from another struct type, whose fields are not looked at
							say("converts "+v.X.Type().String()+" to a struct with", in)
						}
					}
				}
			}
		}
	}
	return true
}
