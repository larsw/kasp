% 0/1 knapsack: the most valuable set of items whose weights fit the capacity.
% Input: item(Id,Weight,Value) and capacity(C).
{ take(I) } :- item(I,_,_).
:- capacity(C), #sum { W,I : take(I), item(I,W,_) } > C.
#maximize { V,I : take(I), item(I,_,V) }.
#show take/1.
