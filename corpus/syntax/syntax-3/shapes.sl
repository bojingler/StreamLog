data geo::shape = geo::dot | geo::rect(int, int)
pred geo::area : +geo::shape × −int
geo::area(geo::dot, 0) :- 0
geo::area(geo::rect(w, h), n) :- n = w * h . 0
