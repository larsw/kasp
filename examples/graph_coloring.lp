% Graph coloring: give every node one of k colors so that adjacent nodes differ.
% Input: node/1 and edge/2. The constant k is the number of colors.
#const k = 3.
color(1..k).
1 { paint(N,C) : color(C) } 1 :- node(N).
:- edge(X,Y), paint(X,C), paint(Y,C).
#show paint/2.
