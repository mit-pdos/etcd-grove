// Command stdlog-routes lists the functions through which Go code reaches the memory of the standard logger, package log's `std`,
// or its writer. `etc/stdlog-check.py --routes` runs it and compares the list with the check's.
//
//	stdlog-routes [-v] [-redirect] DIR...    (each DIR in a Go module: every package of ./... and its dependencies)
//
// It reads types, not text. Three steps:
//
//  1. seeds: every function of package log that uses the variable `std`, but not only to print through it: `std.output(...)` and
//     `std.SetFlags`, `std.Flags`, `std.SetPrefix`, `std.Prefix`, which leave the writer alone and give nothing of it;
//  2. the functions that use a seed, or a function found so far, by name (a call or a value), in any package;
//  3. every use of `os.Stderr` that assigns through it (`*os.Stderr = ...`): `std` writes to that file.
//
// With -redirect it lists something else, for `etc/redirect-check.py --routes`: the functions that make or use an HTTP client that follows
// redirects. Seeds: a use of `http.DefaultClient`; a zero `http.Client` (`new`, `var`); a literal of one whose `CheckRedirect` is not a
// function literal that only returns `http.ErrUseLastResponse`. Steps 2 and 3 as above, through package variables too.
//
// It does not see: a call through an interface, a function value or reflection; assembly; `go:linkname` (listed if the name is log's);
// files that the build tags of this platform leave out; test files.
package main

import (
	"bytes"
	"encoding/json"
	"flag"
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"io"
	"log"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
)

type pkg struct {
	ImportPath, Dir, Export, Name string
	GoFiles, CgoFiles             []string
	ImportMap                     map[string]string
	Error                         *struct{ Err string }
}

// harmless are the uses `std.M` that neither change nor give the writer.
var harmless = map[string]bool{"output": true, "SetFlags": true, "Flags": true, "SetPrefix": true, "Prefix": true}

var redirect = flag.Bool("redirect", false, "list what uses an HTTP client that follows redirects")

func main() {
	log.SetFlags(0)
	verbose := flag.Bool("v", false, "print why each function is listed")
	flag.Parse()
	pkgs := map[string]*pkg{}
	for _, dir := range flag.Args() {
		cmd := exec.Command("go", "list", "-e", "-deps", "-export", "-json=ImportPath,Dir,Export,Name,GoFiles,CgoFiles,ImportMap,Error", "./...", "log", "log/slog", "log/syslog", "net/http")
		cmd.Dir, cmd.Stderr = dir, io.Discard
		out, err := cmd.Output()
		if err != nil && len(out) == 0 {
			log.Fatalf("%s: go list: %v", dir, err)
		}
		n := 0
		for d := json.NewDecoder(bytes.NewReader(out)); ; {
			p := new(pkg)
			if err := d.Decode(p); err == io.EOF {
				break
			} else if err != nil {
				log.Fatal(err)
			}
			n++
			if q := pkgs[p.ImportPath+"\x00"+p.Dir]; q == nil {
				pkgs[p.ImportPath+"\x00"+p.Dir] = p
			}
		}
		log.Printf("%s: %d packages", dir, n)
	}
	uses := map[string]map[string]bool{} // function -> functions it names
	why := map[string]string{}
	broken := 0
	for _, p := range pkgs {
		if p.ImportPath == "unsafe" || len(p.GoFiles)+len(p.CgoFiles) == 0 {
			continue
		}
		if !scan(p, pkgs, uses, why) {
			broken++
			if *verbose {
				log.Printf("type errors: %s (%s)", p.ImportPath, p.Dir)
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for f, us := range uses {
			if why[f] != "" {
				continue
			}
			for u := range us {
				if why[u] != "" {
					why[f], changed = "uses "+u, true
					break
				}
			}
		}
	}
	var names []string
	for f := range why {
		names = append(names, f)
	}
	sort.Strings(names)
	for _, f := range names {
		if *verbose {
			fmt.Printf("%s\t%s\n", f, why[f])
		} else {
			fmt.Println(f)
		}
	}
	log.Printf("%d packages, %d with type errors, %d functions listed", len(pkgs), broken, len(names))
}

// scan type-checks p and records what each of its functions names.
func scan(p *pkg, pkgs map[string]*pkg, uses map[string]map[string]bool, why map[string]string) bool {
	fset := token.NewFileSet()
	var files []*ast.File
	for _, f := range append(append([]string{}, p.GoFiles...), p.CgoFiles...) {
		if !filepath.IsAbs(f) {
			f = filepath.Join(p.Dir, f)
		}
		a, err := parser.ParseFile(fset, f, nil, parser.ParseComments)
		if err != nil {
			log.Fatal(err)
		}
		for _, cg := range a.Comments {
			for _, c := range cg.List {
				if s := strings.Fields(c.Text); !*redirect && len(s) == 3 && s[0] == "//go:linkname" && (strings.HasPrefix(s[2], "log.") || strings.HasPrefix(s[2], "log/")) {
					why[p.ImportPath+"."+s[1]] = "linkname " + s[2]
				}
			}
		}
		files = append(files, a)
	}
	ok := true
	lookup := func(path string) (io.ReadCloser, error) {
		if m := p.ImportMap[path]; m != "" {
			path = m
		}
		var got *pkg
		for _, q := range pkgs {
			if q.ImportPath == path && q.Export != "" {
				got = q
				break
			}
		}
		if got == nil {
			return nil, fmt.Errorf("no export data: %s", path)
		}
		return os.Open(got.Export)
	}
	conf := types.Config{Importer: importer.ForCompiler(fset, "gc", lookup), FakeImportC: true, Error: func(error) { ok = false }}
	info := &types.Info{Uses: map[*ast.Ident]types.Object{}, Types: map[ast.Expr]types.TypeAndValue{}}
	conf.Check(p.ImportPath, fset, files, info)
	note := func(name string, n ast.Node) {
		m := uses[name]
		if m == nil {
			m = map[string]bool{}
			uses[name] = m
		}
		skip := map[*ast.Ident]bool{}
		ast.Inspect(n, func(n ast.Node) bool {
			if *redirect {
				if w := follows(n, info); w != "" {
					why[name] = w
				}
				if id, isID := n.(*ast.Ident); isID {
					switch o := info.Uses[id].(type) {
					case *types.Func:
						m[o.Origin().FullName()] = true
					case *types.Var:
						if v := full(o); v != "" {
							m[o.Pkg().Path()+".var "+o.Name()] = true
						}
					}
				}
				return true
			}
			switch n := n.(type) {
			case *ast.SelectorExpr:
				if x, isID := n.X.(*ast.Ident); isID && p.ImportPath == "log" && harmless[n.Sel.Name] {
					skip[x] = true
				}
			case *ast.AssignStmt:
				for _, l := range n.Lhs {
					if s, isStar := l.(*ast.StarExpr); isStar {
						if e, isSel := s.X.(*ast.SelectorExpr); isSel && full(info.Uses[e.Sel]) == "os.Stderr" {
							why[name] = "assigns through os.Stderr"
						}
					}
				}
			case *ast.Ident:
				switch o := info.Uses[n].(type) {
				case *types.Func:
					m[o.Origin().FullName()] = true
				case *types.Var:
					if full(o) == "log.std" && !skip[n] {
						why[name] = "uses log.std"
					}
				}
			}
			return true
		})
	}
	for _, f := range files {
		for _, d := range f.Decls {
			switch d := d.(type) {
			case *ast.FuncDecl:
				note(declName(p.ImportPath, d), d)
			case *ast.GenDecl:
				for _, s := range d.Specs {
					if v, isVal := s.(*ast.ValueSpec); isVal && (len(v.Values) > 0 || *redirect) {
						for i, x := range v.Names {
							if i == 0 || *redirect {
								note(p.ImportPath+".var "+x.Name, v)
							}
						}
					}
				}
			}
		}
	}
	return ok
}

func isClient(e ast.Expr, info *types.Info) bool {
	t := info.Types[e].Type
	return t != nil && types.TypeString(t, nil) == "net/http.Client"
}

// follows says how n makes or names a client that follows redirects, if it does.
func follows(n ast.Node, info *types.Info) string {
	switch n := n.(type) {
	case *ast.Ident:
		if full(info.Uses[n]) == "net/http.DefaultClient" {
			return "uses net/http.DefaultClient"
		}
	case *ast.CallExpr:
		if f, isID := n.Fun.(*ast.Ident); isID && f.Name == "new" && len(n.Args) == 1 && isClient(n.Args[0], info) {
			return "a zero http.Client"
		}
	case *ast.ValueSpec:
		if n.Type != nil && len(n.Values) == 0 && isClient(n.Type, info) {
			return "a zero http.Client"
		}
	case *ast.CompositeLit:
		if !isClient(n, info) {
			return ""
		}
		for _, e := range n.Elts {
			if kv, isKV := e.(*ast.KeyValueExpr); isKV {
				if k, isID := kv.Key.(*ast.Ident); isID && k.Name == "CheckRedirect" && lastResponse(kv.Value, info) {
					return ""
				}
			}
		}
		return "an http.Client that may follow redirects"
	}
	return ""
}

// lastResponse: e is `func(...) error { return http.ErrUseLastResponse }`.
func lastResponse(e ast.Expr, info *types.Info) bool {
	f, isFunc := e.(*ast.FuncLit)
	if !isFunc || len(f.Body.List) != 1 {
		return false
	}
	r, isRet := f.Body.List[0].(*ast.ReturnStmt)
	if !isRet || len(r.Results) != 1 {
		return false
	}
	s, isSel := r.Results[0].(*ast.SelectorExpr)
	return isSel && full(info.Uses[s.Sel]) == "net/http.ErrUseLastResponse"
}

func full(o types.Object) string {
	if o == nil || o.Pkg() == nil || o.Parent() != o.Pkg().Scope() {
		return ""
	}
	return o.Pkg().Path() + "." + o.Name()
}

// declName is d's (*types.Func).FullName, without its type parameters.
func declName(path string, d *ast.FuncDecl) string {
	if d.Recv == nil {
		return path + "." + d.Name.Name
	}
	t, star := d.Recv.List[0].Type, ""
	if s, isStar := t.(*ast.StarExpr); isStar {
		t, star = s.X, "*"
	}
	switch g := t.(type) {
	case *ast.IndexExpr:
		t = g.X
	case *ast.IndexListExpr:
		t = g.X
	}
	return fmt.Sprintf("(%s%s.%s).%s", star, path, t.(*ast.Ident).Name, d.Name.Name)
}
