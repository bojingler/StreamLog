% Fixture of the contract cases (conformance/contract). Not from the specification: see
% the README of this directory.
Ext: out : ch(int),  go : ch(int)

proc show  : +fut(int)
show(f)     :- wait f(r) . out⟨r⟩ . 0
proc late  : prom(int)
late(u)     :- go(x) . (u := x) . 0
proc emit  : +int
emit(n)     :- out⟨n⟩ . 0
proc nop   : +int
nop(n)      :- 0
proc gen   : +int
gen(n)      :- spawn nop(n) . gen(n) . 0
proc send3 : +ch(int)
send3(c)    :- c⟨1⟩ . c⟨2⟩ . c⟨3⟩ . 0
proc put   : +ch(int) × +int
put(c, n)   :- c⟨n⟩ . 0
proc take  : +ch(int)
take(c)     :- c(x) . out⟨x⟩ . 0
proc sink  : +ch(int)
sink(c)     :- c(x) . sink(c) . 0
proc feed  : +ch(int)
feed(c)     :- c⟨0⟩ . feed(c) . 0
proc put_then_emit : +ch(int)
put_then_emit(c) :- c⟨5⟩ . out⟨1⟩ . 0

% case: C14 (not from the specification), over fixtures/contract.sl.
% The dense plan of ext(p) (A8): a recursion over a binary relation of 256 constants whose
% factor is dense enough (8,192 of the 65,536 pairs) that the bulk engine computes its rounds
% as products of bit matrices on the device (`streamlog plan` says "dense, n = 256"). The
% 256 nodes lie in 8 parts of 32 in a ring; every node has an edge to every node of the next
% part, so from n0 every node is reached, in 8 rounds. Its events are the reference
% machine's, which computes ext(p) by the definition.
% script: out!256 ✓
data node = n0 | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10 | n11 | n12 | n13 | n14 | n15 | n16 | n17 | n18 | n19 | n20 | n21 | n22 | n23 | n24 | n25 | n26 | n27 | n28 | n29 | n30 | n31 | n32 | n33 | n34 | n35 | n36 | n37 | n38 | n39 | n40 | n41 | n42 | n43 | n44 | n45 | n46 | n47 | n48 | n49 | n50 | n51 | n52 | n53 | n54 | n55 | n56 | n57 | n58 | n59 | n60 | n61 | n62 | n63 | n64 | n65 | n66 | n67 | n68 | n69 | n70 | n71 | n72 | n73 | n74 | n75 | n76 | n77 | n78 | n79 | n80 | n81 | n82 | n83 | n84 | n85 | n86 | n87 | n88 | n89 | n90 | n91 | n92 | n93 | n94 | n95 | n96 | n97 | n98 | n99 | n100 | n101 | n102 | n103 | n104 | n105 | n106 | n107 | n108 | n109 | n110 | n111 | n112 | n113 | n114 | n115 | n116 | n117 | n118 | n119 | n120 | n121 | n122 | n123 | n124 | n125 | n126 | n127 | n128 | n129 | n130 | n131 | n132 | n133 | n134 | n135 | n136 | n137 | n138 | n139 | n140 | n141 | n142 | n143 | n144 | n145 | n146 | n147 | n148 | n149 | n150 | n151 | n152 | n153 | n154 | n155 | n156 | n157 | n158 | n159 | n160 | n161 | n162 | n163 | n164 | n165 | n166 | n167 | n168 | n169 | n170 | n171 | n172 | n173 | n174 | n175 | n176 | n177 | n178 | n179 | n180 | n181 | n182 | n183 | n184 | n185 | n186 | n187 | n188 | n189 | n190 | n191 | n192 | n193 | n194 | n195 | n196 | n197 | n198 | n199 | n200 | n201 | n202 | n203 | n204 | n205 | n206 | n207 | n208 | n209 | n210 | n211 | n212 | n213 | n214 | n215 | n216 | n217 | n218 | n219 | n220 | n221 | n222 | n223 | n224 | n225 | n226 | n227 | n228 | n229 | n230 | n231 | n232 | n233 | n234 | n235 | n236 | n237 | n238 | n239 | n240 | n241 | n242 | n243 | n244 | n245 | n246 | n247 | n248 | n249 | n250 | n251 | n252 | n253 | n254 | n255
data part = b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7
table part_of : −node × −part rows (n0, b0), (n1, b0), (n2, b0), (n3, b0), (n4, b0), (n5, b0), (n6, b0), (n7, b0), (n8, b0), (n9, b0), (n10, b0), (n11, b0), (n12, b0), (n13, b0), (n14, b0), (n15, b0), (n16, b0), (n17, b0), (n18, b0), (n19, b0), (n20, b0), (n21, b0), (n22, b0), (n23, b0), (n24, b0), (n25, b0), (n26, b0), (n27, b0), (n28, b0), (n29, b0), (n30, b0), (n31, b0), (n32, b1), (n33, b1), (n34, b1), (n35, b1), (n36, b1), (n37, b1), (n38, b1), (n39, b1), (n40, b1), (n41, b1), (n42, b1), (n43, b1), (n44, b1), (n45, b1), (n46, b1), (n47, b1), (n48, b1), (n49, b1), (n50, b1), (n51, b1), (n52, b1), (n53, b1), (n54, b1), (n55, b1), (n56, b1), (n57, b1), (n58, b1), (n59, b1), (n60, b1), (n61, b1), (n62, b1), (n63, b1), (n64, b2), (n65, b2), (n66, b2), (n67, b2), (n68, b2), (n69, b2), (n70, b2), (n71, b2), (n72, b2), (n73, b2), (n74, b2), (n75, b2), (n76, b2), (n77, b2), (n78, b2), (n79, b2), (n80, b2), (n81, b2), (n82, b2), (n83, b2), (n84, b2), (n85, b2), (n86, b2), (n87, b2), (n88, b2), (n89, b2), (n90, b2), (n91, b2), (n92, b2), (n93, b2), (n94, b2), (n95, b2), (n96, b3), (n97, b3), (n98, b3), (n99, b3), (n100, b3), (n101, b3), (n102, b3), (n103, b3), (n104, b3), (n105, b3), (n106, b3), (n107, b3), (n108, b3), (n109, b3), (n110, b3), (n111, b3), (n112, b3), (n113, b3), (n114, b3), (n115, b3), (n116, b3), (n117, b3), (n118, b3), (n119, b3), (n120, b3), (n121, b3), (n122, b3), (n123, b3), (n124, b3), (n125, b3), (n126, b3), (n127, b3), (n128, b4), (n129, b4), (n130, b4), (n131, b4), (n132, b4), (n133, b4), (n134, b4), (n135, b4), (n136, b4), (n137, b4), (n138, b4), (n139, b4), (n140, b4), (n141, b4), (n142, b4), (n143, b4), (n144, b4), (n145, b4), (n146, b4), (n147, b4), (n148, b4), (n149, b4), (n150, b4), (n151, b4), (n152, b4), (n153, b4), (n154, b4), (n155, b4), (n156, b4), (n157, b4), (n158, b4), (n159, b4), (n160, b5), (n161, b5), (n162, b5), (n163, b5), (n164, b5), (n165, b5), (n166, b5), (n167, b5), (n168, b5), (n169, b5), (n170, b5), (n171, b5), (n172, b5), (n173, b5), (n174, b5), (n175, b5), (n176, b5), (n177, b5), (n178, b5), (n179, b5), (n180, b5), (n181, b5), (n182, b5), (n183, b5), (n184, b5), (n185, b5), (n186, b5), (n187, b5), (n188, b5), (n189, b5), (n190, b5), (n191, b5), (n192, b6), (n193, b6), (n194, b6), (n195, b6), (n196, b6), (n197, b6), (n198, b6), (n199, b6), (n200, b6), (n201, b6), (n202, b6), (n203, b6), (n204, b6), (n205, b6), (n206, b6), (n207, b6), (n208, b6), (n209, b6), (n210, b6), (n211, b6), (n212, b6), (n213, b6), (n214, b6), (n215, b6), (n216, b6), (n217, b6), (n218, b6), (n219, b6), (n220, b6), (n221, b6), (n222, b6), (n223, b6), (n224, b7), (n225, b7), (n226, b7), (n227, b7), (n228, b7), (n229, b7), (n230, b7), (n231, b7), (n232, b7), (n233, b7), (n234, b7), (n235, b7), (n236, b7), (n237, b7), (n238, b7), (n239, b7), (n240, b7), (n241, b7), (n242, b7), (n243, b7), (n244, b7), (n245, b7), (n246, b7), (n247, b7), (n248, b7), (n249, b7), (n250, b7), (n251, b7), (n252, b7), (n253, b7), (n254, b7), (n255, b7)
table next : −part × −part rows (b0, b1), (b1, b2), (b2, b3), (b3, b4), (b4, b5), (b5, b6), (b6, b7), (b7, b0)
table start : −node rows (n0)

pred edge : −node × −node
edge(x, y) :- (∃b:part) (∃c:part) part_of(x, b) . next(b, c) . part_of(y, c) . 0

pred reach : −node × −node
reach(x, y) :- start(x) . edge(x, y) . 0
reach(x, z) :- (∃y:node) reach(x, y) . edge(y, z) . 0

main = (∃s:set(node)) (∃y:node) (s = @gpu all(y : reach(n0, y))) . (∃n:int) once set::card(s, n) . out⟨n⟩ . 0
